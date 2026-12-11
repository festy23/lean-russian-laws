# Полный прогон 11 декабря 2026 года

Редакция публикации 06.10.2022. Карта закреплена до старта исполнителей. Основной источник и порядок извлечения описаны в [плане](../../PLAN.md), постатейные привязки — в [реестре](../../CONSTITUTION-COVERAGE.md).

Номер официального опубликования — 0001202210060013 от 06.10.2022, реквизиты сверены по [карточке Президентской библиотеки](https://www.prlib.ru/item/1395513). В прогоне использован уже сохранённый PDF со страницы Росздравнадзора. Хеши PDF и TXT совпали с реестром, весь TXT сверен с текстовым слоем PDF. Прямой запрос официального PDF завершился тайм-аутом, поэтому визуальная постраничная сверка с официальным оригиналом остаётся открытой. [Распределение строк и зависимости модулей](snapshot.json).

| ID | Родитель и основной участок | Модуль | Исполнитель перевода | Связи для сверки |
|---|---|---|---|---|
| pre | Преамбула | Framing (Preamble) | t11_pre | 1–3 |
| ch01 | Глава 1, 1–16 | ChapterOne, Constitution, ChapterOneChecks | t11_ch01 | 65, 76, 79, 132, 135 |
| civil | Глава 2, 17–32 | ChapterTwo/Civil | t11_civil | 3, 56 |
| social | Глава 2, 33–48 | ChapterTwo/Social | t11_social | 7, 56 |
| justice | Глава 2, 49–64 | ChapterTwo/Justice | t11_justice | 23, 34, 40, 46–54, 135 |
| fed | Глава 3, 65–70 | Federation | t11_fed | 5, 102, 137 |
| powers | Глава 3, 71–79.1 | Federation | t11_powers | 4, 5, 15, 125 |
| presidency | Глава 4, 80–84 | President | t11_presidency | 95, 102–103, 110–112 |
| presidentialacts | Глава 4, 85–93 | President | t11_presidentialacts | 102, 109, 125 |
| chambers | Глава 5, 94–103.1 | Parliament | t11_chambers | 65, 83, 93 |
| legislation | Глава 5, 104–109 | Parliament | t11_legislation | 84, 111–112, 117, 134–136 |
| ch06 | Глава 6, 110–117 | Government | t11_ch06 | 83, 103, 109 |
| courts | Глава 7, 118–128 | Judiciary | t11_courts | 83, 95, 102, 107–108 |
| prosecutors | Глава 7, 129 | Judiciary | t11_prosecutors | 83, 102 |
| ch08 | Глава 8, 130–133 | Municipal | t11_ch08 | 12, 72 |
| ch09 | Глава 9, 134–137 | Amendments | t11_ch09 | 64, 65, 95, 104, 108 |
| transition | Раздел второй, п. 1–9 | Framing (Transitional) | t11_transition | 22, 91, 95, 98 |

Для глав 2, 3, 4, 5 и 7 предусмотрены отдельные сборные проверки ch02–ch05 и ch07.

## Итог

На зафиксированном тексте рассмотрены 612 позиций реестра, включая преамбулу, 142 заголовка статей (ст. 127 отмечена как исключённая), 336 частей, 124 буквенных пункта и девять переходных пунктов. Завершены 17 заданий переводчиков и 22 независимых задания ревьюеров. Пять из них проверяли стыки разделённых глав. Итоговые хеши всех локальных импортов сверены с отдельными заключениями.

- [Ст. 105 ч. 4](../../constituion-rf/chapter-05/Parliament.lean#L298). Прежде одобрение и отклонение одного закона можно было задать одновременно. Теперь решение об отклонении — отдельный исход рассмотрения. Проверены право создать согласительную комиссию и обязанность Думы повторно рассмотреть закон после согласования. [Повторная проверка](reviewers/legislation.md).
- [Ст. 112 ч. 2](../../constituion-rf/chapter-06/Government.lean#L43). Прежняя формула требовала решения Думы даже до представления кандидатуры. Теперь семидневный срок для обычной процедуры привязан к факту представления. [Повторная проверка](reviewers/ch06.md).
- [Раздел второй, п. 7](reviewers/transition.md). К постоянному контролю двухлетнего срока первого созыва Совета Федерации добавлен симметричный пример для Думы. Удаление любой из палат из формулы обнаруживает соответствующий тест.

В чистой копии собраны WholeConstitution и 33 дополнительные регрессионные теоремы. Из 275 основных теорем 256 доказаны без аксиом, девять используют propext, десять используют propext и Quot.sound. Семь мутационных наборов обнаружили 118 из 118 заданных подмен (30 + 14 + 6 + 19 + 24 + 12 + 13). Отдельные эксперименты ревьюеров приведены в их отчётах. [Журнал чистой сборки и проверок](clean-build.log).

Проверенные сценарии не дали примера юридической коллизии в этой редакции. Значение оценочных понятий, факты конкретного дела и содержание отсылочных актов в ряде формул задаются извне. Исчерпывающая непротиворечивость Конституции остаётся открытым вопросом.

## Передача и независимая приёмка

| Участок | Отчёт переводчика | Независимый запуск и отчёт | Хеши модели и зависимостей | Вердикт |
| --- | --- | --- | --- | --- |
| pre | [t11_pre](authors/pre.md) | [r11_pre](reviewers/pre.md) | Framing 88f7d602ce | Принят в пределах отчёта |
| ch01 | [t11_ch01](authors/ch01.md) | [r11_ch01](reviewers/ch01.md) | ChapterOne efe01cdce7, ChapterOneChecks 823f58d0d4, Constitution 6c3f0b0bbf | Принят в пределах отчёта |
| civil | [t11_civil](authors/civil.md) | [r11_civil](reviewers/civil.md) | Civil 84fe8f0c43 | Принят в пределах отчёта |
| social | [t11_social](authors/social.md) | [r11_social](reviewers/social.md) | Social 7afd9d5e92 | Принят в пределах отчёта |
| justice | [t11_justice](authors/justice.md) | [r11_justice](reviewers/justice.md) | Justice e9bb7d1080 | Принят в пределах отчёта |
| ch02 | [t11_civil](authors/civil.md), [t11_social](authors/social.md), [t11_justice](authors/justice.md) | [r11_ch02](reviewers/ch02.md) | Checks bf2eaaa95b, Civil 84fe8f0c43, Justice e9bb7d1080, Social 7afd9d5e92 | Принят в пределах отчёта |
| fed | [t11_fed](authors/fed.md) | [r11_fed](reviewers/fed.md) | Federation 22ed34d506 | Принят в пределах отчёта |
| powers | [t11_powers](authors/powers.md) | [r11_powers](reviewers/powers.md) | Federation 22ed34d506 | Принят в пределах отчёта |
| ch03 | [t11_fed](authors/fed.md), [t11_powers](authors/powers.md) | [r11_ch03](reviewers/ch03.md) | Federation 22ed34d506 | Принят в пределах отчёта |
| presidency | [t11_presidency](authors/presidency.md) | [r11_presidency](reviewers/presidency.md) | Parliament e98868e0a3, President 7fde11357a | Принят в пределах отчёта |
| presidentialacts | [t11_presidentialacts](authors/presidentialacts.md) | [r11_presidentialacts](reviewers/presidentialacts.md) | Parliament e98868e0a3, President 7fde11357a | Принят в пределах отчёта |
| ch04 | [t11_presidency](authors/presidency.md), [t11_presidentialacts](authors/presidentialacts.md) | [r11_ch04](reviewers/ch04.md) | Parliament e98868e0a3, President 7fde11357a | Принят в пределах отчёта |
| chambers | [t11_chambers](authors/chambers.md) | [r11_chambers](reviewers/chambers.md) | Parliament e98868e0a3 | Принят в пределах отчёта |
| legislation | [t11_legislation](authors/legislation.md) | [r11_legislation](reviewers/legislation.md) | Parliament e98868e0a3 | Принят в пределах отчёта |
| ch05 | [t11_chambers](authors/chambers.md), [t11_legislation](authors/legislation.md) | [r11_ch05](reviewers/ch05.md) | Parliament e98868e0a3 | Принят в пределах отчёта |
| ch06 | [t11_ch06](authors/ch06.md) | [r11_ch06](reviewers/ch06.md) | Government eb8028ed6a | Принят в пределах отчёта |
| courts | [t11_courts](authors/courts.md) | [r11_courts](reviewers/courts.md) | Judiciary fc7001f7ed | Принят в пределах отчёта |
| prosecutors | [t11_prosecutors](authors/prosecutors.md) | [r11_prosecutors](reviewers/prosecutors.md) | Judiciary fc7001f7ed | Принят в пределах отчёта |
| ch07 | [t11_courts](authors/courts.md), [t11_prosecutors](authors/prosecutors.md) | [r11_ch07](reviewers/ch07.md) | Judiciary fc7001f7ed | Принят в пределах отчёта |
| ch08 | [t11_ch08](authors/ch08.md) | [r11_ch08](reviewers/ch08.md) | Municipal 9896d1169b | Принят в пределах отчёта |
| ch09 | [t11_ch09](authors/ch09.md) | [r11_ch09](reviewers/ch09.md) | Amendments de2001c6f3, Parliament e98868e0a3 | Принят в пределах отчёта |
| transition | [t11_transition](authors/transition.md) | [r11_transition](reviewers/transition.md) | Framing 88f7d602ce | Принят в пределах отчёта |
