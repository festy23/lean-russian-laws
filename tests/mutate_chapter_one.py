"""Run constitutional mutations against the chapter and its independent checks."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = [
    ("ст. 5: подменить устав конституцией", "| _ => .«устав»", "| _ => .«конституция»",
     "republicAndRegionDiffer"),
    ("ст. 13: слить два прочтения", "d.violentChange && d.integrityHarm",
     "d.violentChange || d.integrityHarm", "readingsDiffer"),
    ("ст. 13: игнорировать действия", "prohibitedDirection reading goals || prohibitedDirection reading actions",
     "prohibitedDirection reading goals", "actionsAloneSuffice"),
    ("ст. 13: пропустить религиозную рознь", "d.nationalHatred || d.religiousHatred",
     "d.nationalHatred", "religiousHatredAlone"),
    ("ст. 14: заменить равенство объединений рефлексивностью", "∀ g h, «равныПередЗаконом» g h",
     "∀ g, «равныПередЗаконом» g g", "equalityBetweenDistinctReligiousGroupsRequired"),
    ("1.1 демократия", "«демократическое» ∧",
     "True ∧", "democracyRequired"),
    ("2 высшая ценность", "«человекЕгоПраваИСвободыВысшаяЦенность» ∧",
     "True ∧", "highestValueRequired"),
    ("3.1 носитель суверенитета", "«носительСуверенитета» «многонациональныйНародРФ» ∧",
     "True ∧", "peopleHoldSovereignty"),
    ("3.2 оставить непосредственный канал", "∀ c, «народОсуществляетВласть» c",
     "«народОсуществляетВласть» .«непосредственно»", "localChannelRequired"),
    ("3.3 оставить референдум", "∀ e, «высшееНепосредственноеВыражение» e",
     "«высшееНепосредственноеВыражение» .«референдум»", "freeElectionsRequired"),
    ("3.4 оставить захват власти", "∀ o, «преследованиеПоФедеральномуЗакону» o",
     "«преследованиеПоФедеральномуЗакону» .«захватВласти»", "appropriationProsecuted"),
    ("4.1 обратить импликацию", "«территорияРФ» x → «суверенитетРФ» x",
     "«суверенитетРФ» x → «территорияРФ» x", "sovereigntyRequiredInside"),
    ("4.1 снять требование суверенитета", "«территорияРФ» x → «суверенитетРФ» x",
     "«территорияРФ» x → True", "sovereigntyRequiredInside"),
    ("4.2 убрать федеральные законы", "∀ i, «верховенство» i x",
     "«верховенство» .«конституция» x", "federalLawSupreme"),
    ("4.3 убрать неприкосновенность", "∧ «рфОбеспечиваетНеприкосновенность»",
     "∧ True", "inviolabilityRequired"),
    ("5.1 рефлексивность", "∀ x y, «равноправны» x y",
     "∀ x, «равноправны» x x", "distinctSubjectsEqual"),
    ("5.2 конституция края", "| _ => .«устав»",
     "| .«край» => .«конституция»\n  | _ => .«устав»", "kraiHasCharter"),
    ("5.3 убрать самоопределение", "∀ f, «основаФедеративногоУстройства» f",
     "∀ f, f ≠ .«самоопределениеНародов» → «основаФедеративногоУстройства» f", "selfDeterminationRequired"),
    ("5.4 рефлексивность", "∀ x y b, «равноправныВоВзаимоотношениях» x y b",
     "∀ x b, «равноправныВоВзаимоотношениях» x x b", "distinctSubjectsEqualBeforeFederalBody"),
    ("6.2 распространить норму за пределы РФ", "«гражданинРФ» x → «наТерриторииРФ» x →",
     "«гражданинРФ» x → True →", "territorialScope"),
    ("6.2 убрать права", "«всеКонституционныеПраваИСвободы» x ∧",
     "True ∧", "citizensRightsRequired"),
    ("11.2 принять делегирование за статус органа субъекта",
     "«осуществляетВласть» s b .regionalAuthority ↔", "«осуществляетВласть» s b .delegatedPower ↔",
     "delegatedPowerCompatible"),
    ("12 убрать гарантию", "∧ «гарантированоМСУ» ∧",
     "∧ True ∧", "localGovernmentGuarantee"),
    ("13.3 убрать многопартийность", "∧ «признанаМногопартийность»",
     "∧ True", "multipartyRequired"),
    ("13.5 исключить социальную рознь", "d.armedGroups || d.socialHatred ||",
     "d.armedGroups ||", "socialHatredGround"),
    ("14.2 убрать отделение", "(∀ g, «отделеноОтГосударства» g) ∧",
     "True ∧", "religiousSeparationRequired"),
    ("15.1 убрать прямое действие", "∧ «прямоеДействие» ∧",
     "∧ True ∧", "directEffectRequired"),
    ("15.2 исключить законы", "∀ a t, «обязанСоблюдать» a t",
     "∀ a, «обязанСоблюдать» a .«конституция»", "statutesMustBeObserved"),
    ("16.1 исключить основы", "«положениеГлавыОдин» p → «основаСтроя» p",
     "«положениеГлавыОдин» p → True", "chapterOneFoundations"),
    ("16.2 снять соответствие", "«иноеПоложениеКонституции» p → «обязаноСоответствоватьОсновам» p",
     "«иноеПоложениеКонституции» p → True", "otherProvisionsMustConform"),
]


def main():
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        chapter = Path("constituion-rf/chapter-01")
        shutil.copytree(ROOT / chapter, work / chapter)
        for name in ("lean-toolchain", "lakefile.toml"):
            shutil.copyfile(ROOT / name, work / name)
        subprocess.run(["lake", "build", "ChapterOne"], cwd=work, check=True)
        model = work / chapter / "ChapterOne.lean"
        original = model.read_text()
        for label, old, new, witness in MUTATIONS:
            if original.count(old) != 1:
                raise ValueError(f"Обновите место замены: {label}")
            model.write_text(original.replace(old, new))
            run = subprocess.run(["lake", "build", "ChapterOne"], cwd=work, text=True, capture_output=True)
            # Учитываем ошибку доказательства именно в объявлении ожидаемой теоремы.
            failures = re.findall(r'error: .*?(ChapterOne(?:Checks)?\.lean):(\d+):\d+:',
                                  run.stdout + run.stderr)
            owners = []
            for filename, line in failures:
                prefix = (work / chapter / filename).read_text().splitlines()[:int(line)]
                names = re.findall(r'^theorem (\w+)', '\n'.join(prefix), re.M)
                if names:
                    owners.append(names[-1])
            if not run.returncode or witness not in owners:
                raise RuntimeError(f"{label}: ожидалась ошибка в {witness}\n{run.stdout}{run.stderr}")
            print(f"{label} — {witness}")


if __name__ == "__main__":
    main()
