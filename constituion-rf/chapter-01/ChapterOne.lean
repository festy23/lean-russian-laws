import Constitution

/-! Конституция РФ. Глава 1. Индексы A01.p1 … A16.p2 следуют порядку
положений в sources/constitution-ru.txt. Параметры Prop — юридические
квалификации или нормативные характеристики. Для обязанности/гарантии
они обозначают содержание предписания, а не факт исполнения государством.
Теоремы с гипотезой о соблюдении нормы описывают её следствия. -/
namespace Constitution.ChapterOne

namespace A01
def p1 («демократическое» «федеративное» «правовое» «республиканскаяФорма» : Prop) : Prop :=
  «демократическое» ∧ «федеративное» ∧ «правовое» ∧ «республиканскаяФорма»

inductive Name | «российскаяФедерация» | «россия»
inductive State | «рф»
def denotes : Name → State := fun _ => .«рф»
theorem p2 : denotes .«российскаяФедерация» = denotes .«россия» := rfl
end A01

namespace A02
inductive StateDuty | «признание» | «соблюдение» | «защита»
inductive Protected | «праваЧеловекаИГражданина» | «свободыЧеловекаИГражданина»
def article («человекЕгоПраваИСвободыВысшаяЦенность» : Prop)
    («обязанностьГосударства» : StateDuty → Protected → Prop) : Prop :=
  «человекЕгоПраваИСвободыВысшаяЦенность» ∧ ∀ d p, «обязанностьГосударства» d p
end A02

namespace A03
-- Носитель суверенитета и источник власти — разные роли.
def p1 {Actor : Type} («многонациональныйНародРФ» : Actor) («носительСуверенитета» «источникВласти» : Actor → Prop) :=
  «носительСуверенитета» «многонациональныйНародРФ» ∧ ∀ x, «источникВласти» x ↔ x = «многонациональныйНародРФ»
inductive Channel | «непосредственно» | «органыГосударственнойВласти» | «органыМестногоСамоуправления»
def p2 («народОсуществляетВласть» : Channel → Prop) := ∀ c, «народОсуществляетВласть» c
inductive Expression | «референдум» | «свободныеВыборы»
def p3 («высшееНепосредственноеВыражение» : Expression → Prop) := ∀ e, «высшееНепосредственноеВыражение» e
inductive Offence | «захватВласти» | «присвоениеВластныхПолномочий»
def p4 {Person : Type} («запретПрисваиватьВластьВРФ» : Person → Prop)
    («преследованиеПоФедеральномуЗакону» : Offence → Prop) :=
  (∀ x, «запретПрисваиватьВластьВРФ» x) ∧ ∀ o, «преследованиеПоФедеральномуЗакону» o
theorem uniqueSource {Actor : Type} {people other : Actor} {holder source : Actor → Prop}
    (h : p1 people holder source) (hs : source other) : other = people := (h.2 other).1 hs
end A03

namespace A04
def p1 {Place : Type} («территорияРФ» «суверенитетРФ» : Place → Prop) :=
  ∀ x, «территорияРФ» x → «суверенитетРФ» x
inductive Instrument | «конституция» | «федеральныйЗакон»
def p2 {Place : Type} («территорияРФ» : Place → Prop) («верховенство» : Instrument → Place → Prop) :=
  ∀ x, «территорияРФ» x → ∀ i, «верховенство» i x
def p3 («рфОбеспечиваетЦелостность» «рфОбеспечиваетНеприкосновенность» : Prop) :=
  «рфОбеспечиваетЦелостность» ∧ «рфОбеспечиваетНеприкосновенность»
end A04

namespace A05
inductive Kind | «республика» | «край» | «область» | «федеральныйГород» | «автономнаяОбласть» | «автономныйОкруг»
inductive Charter | «конституция» | «устав»
  deriving DecidableEq
def foundingAct : Kind → Charter
  | .«республика» => .«конституция»
  | _ => .«устав»
-- Subject — субъекты РФ на рассматриваемую дату. Состав и число субъектов каждого вида задаёт ст. 65.
def p1 {Subject : Type} («вид» : Subject → Kind) («входитВРФ» : Subject → Prop)
    («равноправны» : Subject → Subject → Prop) :=
  (∀ k, ∃ s, «вид» s = k) ∧ (∀ s, «входитВРФ» s) ∧ ∀ x y, «равноправны» x y
def p2 {Subject : Type} («вид» : Subject → Kind) («имеетОсновнойАкт» : Subject → Charter → Prop)
    («своеЗаконодательство» «являетсяГосударством» : Subject → Prop) :=
  (∀ s, «имеетОсновнойАкт» s (foundingAct («вид» s)) ∧ «своеЗаконодательство» s) ∧
  ∀ s, «вид» s = .«республика» → «являетсяГосударством» s
inductive Foundation
  | «государственнаяЦелостность» | «единствоСистемыГосударственнойВласти»
  | «разграничениеВеденияИПолномочийМеждуОрганамиГосвластиРФИОрганамиГосвластиСубъектовРФ» | «равноправиеНародов» | «самоопределениеНародов»
def p3 («основаФедеративногоУстройства» : Foundation → Prop) := ∀ f, «основаФедеративногоУстройства» f
def p4 {Subject FederalBody : Type} («равноправныВоВзаимоотношениях» : Subject → Subject → FederalBody → Prop) :=
  ∀ x y b, «равноправныВоВзаимоотношениях» x y b
theorem republicAndRegionDiffer : foundingAct .«республика» ≠ foundingAct .«область» := by decide
end A05

namespace A06
inductive Change | «приобретение» | «прекращение»
def p1 {Ground : Type} («поФедеральномуЗакону» : Change → Prop) («единое» : Prop)
    («равноеНезависимоОтОснования» : Ground → Ground → Prop) :=
  (∀ c, «поФедеральномуЗакону» c) ∧ «единое» ∧ ∀ x y, «равноеНезависимоОтОснования» x y
def p2 {Person : Type} («гражданинРФ» «наТерриторииРФ» «всеКонституционныеПраваИСвободы»
    «несетРавныеКонституционныеОбязанности» : Person → Prop) :=
  ∀ x, «гражданинРФ» x → «наТерриторииРФ» x →
    «всеКонституционныеПраваИСвободы» x ∧ «несетРавныеКонституционныеОбязанности» x
def p3 {Person : Type} («гражданинРФ» «запретЛишенияГражданства» «запретЛишенияПраваИзменить» : Person → Prop) :=
  ∀ x, «гражданинРФ» x → «запретЛишенияГражданства» x ∧ «запретЛишенияПраваИзменить» x
end A06

namespace A07
def p1 («социальноеГосударство» «цельУсловийДляДостойнойЖизни» «цельУсловийДляСвободногоРазвития» : Prop) :=
  «социальноеГосударство» ∧ «цельУсловийДляДостойнойЖизни» ∧ «цельУсловийДляСвободногоРазвития»
inductive Measure
  | «охранаТруда» | «охранаЗдоровья» | «гарантированныйМинимумОплатыТруда»
  | «поддержкаСемьи» | «поддержкаМатеринства» | «поддержкаОтцовства» | «поддержкаДетства»
  | «поддержкаИнвалидов» | «поддержкаПожилыхГраждан» | «развитиеСистемыСоциальныхСлужб»
  | «установлениеГосударственныхПенсий» | «установлениеПособий» | «установлениеИныхГарантийСоцзащиты»
def p2 («предусмотреннаяМера» : Measure → Prop) := ∀ m, «предусмотреннаяМера» m
end A07

-- Допуск иной формы устанавливается внешней юридической квалификацией для данной редакции.
inductive Ownership (recognizedOther : String → Prop) | «частная» | «государственная» | «муниципальная» | «иная» («форма» : {name : String // recognizedOther name})

namespace A08
inductive Guarantee | «единствоЭкономическогоПространства» | «свободноеПеремещениеТоваров» | «свободноеПеремещениеУслуг»
  | «свободноеПеремещениеФинансовыхСредств» | «поддержкаКонкуренции» | «свободаЭкономическойДеятельности»
def p1 («гарантированоВРФ» : Guarantee → Prop) := ∀ g, «гарантированоВРФ» g
def p2 {other : String → Prop} («признается» «защищается» : Ownership other → Prop) («равнымОбразом» : Ownership other → Ownership other → Prop) :=
  (∀ f, «признается» f ∧ «защищается» f) ∧ ∀ f g, «равнымОбразом» f g
end A08

namespace A09
inductive Resource | «земля» | «инойПриродныйРесурс»
def p1 {Territory : Type} («ресурсНаТерриторииРФ» «используетсяКакОсноваЖизниИДеятельностиНародовПроживающихНаТерритории»
    «охраняетсяКакОсноваЖизниИДеятельностиНародовПроживающихНаТерритории» : Resource → Territory → Prop) :=
  ∀ r t, «ресурсНаТерриторииРФ» r t →
    «используетсяКакОсноваЖизниИДеятельностиНародовПроживающихНаТерритории» r t ∧ «охраняетсяКакОсноваЖизниИДеятельностиНародовПроживающихНаТерритории» r t
-- Возможность формы для категории ресурсов. Отдельный участок может иметь специальный режим.
def p2 {other : String → Prop} («возможнаяФорма» : Resource → Ownership other → Prop) := ∀ r f, «возможнаяФорма» r f
end A09

namespace A10
inductive Branch | «законодательная» | «исполнительная» | «судебная»
def article («разделениеНаТриВетви» : Prop) («самостоятельностьОрганов» : Branch → Prop) :=
  «разделениеНаТриВетви» ∧ ∀ b, «самостоятельностьОрганов» b
end A10

namespace A11
inductive Federal | «президент» | «федеральноеСобрание» | «правительство» | «судыРФ»
inductive Chamber | «советФедерации» | «государственнаяДума»
def p1 («осуществляетГосВластьРФ» : Federal → Prop) («палатаФедеральногоСобрания» : Chamber → Prop) :=
  (∀ b, «осуществляетГосВластьРФ» b) ∧ ∀ c, «палатаФедеральногоСобрания» c
-- Институциональный состав органов субъекта. Исполнение переданного полномочия
-- по ст. 78 ч. 3 само по себе не даёт места в этой системе.
inductive Capacity | regionalAuthority | delegatedPower
def p2 {Subject Body : Type} («образованныйСубъектомОрганГосвласти» : Subject → Body → Prop)
    («осуществляетВласть» : Subject → Body → Capacity → Prop) :=
  ∀ s b, «осуществляетВласть» s b .regionalAuthority ↔ «образованныйСубъектомОрганГосвласти» s b
inductive Basis | «конституция» | «федеративныйДоговор» | «инойДоговорОРазграничении»
def p3 («основаниеРазграниченияВеденияИПолномочийФедерацииИСубъектов» : Basis → Prop) :=
  ∀ b, «основаниеРазграниченияВеденияИПолномочийФедерацииИСубъектов» b
end A11

namespace A12
def article {Matter Body : Type} («признаноМСУ» «гарантированоМСУ» : Prop)
    («вКомпетенцииМСУ» «самостоятельноМСУ» : Matter → Prop) («органМСУ» «входитВСистемуОргановГосвласти» : Body → Prop) :=
  «признаноМСУ» ∧ «гарантированоМСУ» ∧ (∀ m, «вКомпетенцииМСУ» m → «самостоятельноМСУ» m) ∧
    ∀ b, «органМСУ» b → ¬ «входитВСистемуОргановГосвласти» b
end A12

namespace A13
def p1 («признаноИдеологическоеМногообразие» : Prop) := «признаноИдеологическоеМногообразие»
inductive Establishment | «государственная» | «обязательная»
def p2 {Idea : Type} («запретУстановленияИдеологии» : Idea → Establishment → Prop) :=
  ∀ i e, «запретУстановленияИдеологии» i e
def p3 («признаноПолитическоеМногообразие» «признанаМногопартийность» : Prop) :=
  «признаноПолитическоеМногообразие» ∧ «признанаМногопартийность»
def p4 {Association : Type} («равныПередЗаконом» : Association → Association → Prop) :=
  ∀ a b, «равныПередЗаконом» a b
-- Для спорного соединения «насильственное изменение ... и нарушение целостности»
-- сохраняем два чтения. Каждый вход — направленность целей либо действий.
inductive Reading | «совместно» | «отдельно»
structure Direction where
  violentChange : Bool
  integrityHarm : Bool
  securityHarm : Bool
  armedGroups : Bool
  socialHatred : Bool
  racialHatred : Bool
  nationalHatred : Bool
  religiousHatred : Bool
inductive Activity | «создание» | «деятельность»
def prohibitedDirection (reading : Reading) (d : Direction) : Bool :=
  let constitutional := match reading with
    | .«совместно» => d.violentChange && d.integrityHarm
    | .«отдельно» => d.violentChange || d.integrityHarm
  constitutional || d.securityHarm || d.armedGroups || d.socialHatred ||
    d.racialHatred || d.nationalHatred || d.religiousHatred
def p5 (reading : Reading) (goals actions : Direction) (_ : Activity) : Bool :=
  prohibitedDirection reading goals || prohibitedDirection reading actions
private def neutral : Direction := ⟨false,false,false,false,false,false,false,false⟩
theorem readingsDiffer :
    p5 .«совместно» {neutral with violentChange := true} neutral .«создание» = false ∧
    p5 .«отдельно» {neutral with violentChange := true} neutral .«создание» = true := by decide
theorem actionsAloneSuffice :
    p5 .«совместно» neutral {neutral with racialHatred := true} .«деятельность» = true := by decide
end A13

namespace A14
def p1 {Religion : Type} («светскоеГосударство» : Prop)
    («запретУстановленияРелигии» : Religion → A13.Establishment → Prop) :=
  «светскоеГосударство» ∧ ∀ r e, «запретУстановленияРелигии» r e
def p2 {Group : Type} («отделеноОтГосударства» : Group → Prop) («равныПередЗаконом» : Group → Group → Prop) :=
  (∀ g, «отделеноОтГосударства» g) ∧ ∀ g h, «равныПередЗаконом» g h
end A14

namespace A15
def p1 {Place Act : Type} («высшаяЮридическаяСила» «прямоеДействие» : Prop)
    («территорияРФ» «применяетсяКонституция» : Place → Prop)
    («законИлиИнойПравовойАктПринятВРФ» «обязанСоответствоватьКонституции» : Act → Prop) :=
  «высшаяЮридическаяСила» ∧ «прямоеДействие» ∧ (∀ x, «территорияРФ» x → «применяетсяКонституция» x) ∧
  ∀ a, «законИлиИнойПравовойАктПринятВРФ» a → «обязанСоответствоватьКонституции» a
inductive Addressee | «органГосвласти» | «органМСУ» | «должностноеЛицо» | «гражданин» | «объединениеГраждан»
inductive Text | «конституция» | «законы»
def p2 («обязанСоблюдать» : Addressee → Text → Prop) := ∀ a t, «обязанСоблюдать» a t
-- Часть 3 использует ранее проверенную модель без повторного кодирования ветвей.
abbrev p3Duty := Article15Part3.mustPublishOfficially
abbrev p3Bar := Article15Part3.applicationForbidden
inductive InternationalSource | «общепризнанныеПринципы» | «общепризнанныеНормы» | «международныеДоговорыРФ»
def p4 {Case : Type} («частьПравовойСистемы» : InternationalSource → Prop)
    («применимыйДоговорРФУстанавливаетИныеПравилаЧемЗакон» «применяютсяПравилаДоговора» : Case → Prop) :=
  (∀ s, «частьПравовойСистемы» s) ∧
    ∀ c, «применимыйДоговорРФУстанавливаетИныеПравилаЧемЗакон» c → «применяютсяПравилаДоговора» c
end A15

namespace A16
def p1 {Provision Change : Type} («положениеГлавыОдин» «основаСтроя» : Provision → Prop)
    («изменяет» : Change → Provision → Prop) («допустимо» «процедураУстановленаКонституцией» : Change → Prop) :=
  (∀ p, «положениеГлавыОдин» p → «основаСтроя» p) ∧
  ∀ c p, «положениеГлавыОдин» p → «изменяет» c p → «допустимо» c → «процедураУстановленаКонституцией» c
def p2 {Provision : Type} («иноеПоложениеКонституции» «обязаноСоответствоватьОсновам» : Provision → Prop) :=
  ∀ p, «иноеПоложениеКонституции» p → «обязаноСоответствоватьОсновам» p
theorem wrongProcedureBarsChange {P C : Type} {ch base : P → Prop} {changes : C → P → Prop}
    {allowed procedure : C → Prop} (h : p1 ch base changes allowed procedure) {c : C} {p : P}
    (hc : ch p) (target : changes c p) (wrong : ¬ procedure c) : ¬ allowed c :=
  fun ok => wrong (h.2 c p hc target ok)
end A16

end Constitution.ChapterOne
