# Передача перевода преамбулы

Сверены строки 9–31 публикации 06.10.2022 в sources/constitution-ru.txt, SHA-256 `dc9b29dd2a45628998351ad748eeeebff7a4400d84547714ddbfa47b4bbfbadf`. Строка «Преамбула» в CONSTITUTION-COVERAGE.md ведёт к Constitution.Preamble.article в Framing.lean. SHA-256 всего модуля `88f7d602cea31908688c148b88d712e1cb13bd7a7732b43954d51249b0549ca0`.

Первый конъюнкт article означает совместно установленного субъекта и акт «Мы, многонациональный народ Российской Федерации, … принимаем КОНСТИТУЦИЮ РОССИЙСКОЙ ФЕДЕРАЦИИ». Второй требует декларирования всех оснований. Ниже указаны конструкторы Ground в порядке текста.

| Слова источника | Основание |
|---|---|
| общей судьбой на своей земле | commonDestinyOnOurLand |
| права и свободы человека, гражданский мир и согласие | affirmHumanRightsAndFreedoms, civilPeaceAndConcord |
| исторически сложившееся государственное единство | preserveHistoricalStateUnity |
| общепризнанных принципов равноправия и самоопределения народов | generallyRecognizedPrinciplesOfEqualityAndSelfDeterminationOfPeoples |
| память предков … любовь и уважение к Отечеству, веру в добро и справедливость | honourAncestorsLoveAndRespectForFatherlandFaithInGoodAndJustice |
| возрождая суверенную государственность России и утверждая незыблемость ее демократической основы | reviveSovereignStatehood, affirmInviolabilityOfDemocraticBasis |
| стремясь обеспечить благополучие и процветание России | seekWelfareAndProsperity |
| ответственности за свою Родину перед нынешним и будущими поколениями | responsibilityToPresentAndFutureGenerations |
| частью мирового сообщества | partOfWorldCommunity |

Смысл составного основания поступает через declaresGround. Для благополучия достаточно самого стремления. Текст не задаёт исключений. Содержательные связи со статьями 1, 2 и 3 касаются демократии, прав человека и многонационального народа как источника власти. Соответствующие нормативные положения определены отдельно в ChapterOne.A01–A03. Процедура голосования и внешнее подтверждение фактов не входят в проверку декларации.

Из корня выполнена команда `PATH=/private/tmp/lean-4.19.0-darwin_aarch64/bin:$PATH python3 tests/check_review_unit.py pre`. Изолированная сборка Framing успешна. Контрольная теорема Constitution.Preamble.futureGenerationsIncluded выводит из article основание о поколениях без аксиом.

Дополнительно к временной копии Framing.lean добавлены следующие дела и выполнен `lean Test.lean` той же версии. Обе проверки прошли.

```lean
namespace Constitution.Preamble
def missingPeace : Ground → Prop
  | .civilPeaceAndConcord => False
  | _ => True
example : article True (fun _ => True) := ⟨trivial, fun _ => trivial⟩
example : ¬ article True missingPeace := fun h => h.2 .civilPeaceAndConcord
end Constitution.Preamble
```

При единственной замене квантора `∀ g, declaresGround g` на `declaresGround .responsibilityToPresentAndFutureGenerations` та же команда вернула 1. В отрицательном деле стало невозможно вывести требование гражданского мира, также перестали типизироваться исходное доказательство теоремы и свидетель полного перечня. Сверка не потребовала правок модуля. Вывод ограничен проверкой по закреплённому тексту, без судебной интерпретации.
