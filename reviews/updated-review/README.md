# Перепроверка с обновлённым lean-law-review

Редакция официальной публикации 06.10.2022. [Источник и способ извлечения](../../PLAN.md), [постатейный реестр](../../CONSTITUTION-COVERAGE.md).

Повторно сверены реквизиты официальной публикации № 0001202210060013 от 6 октября 2022 г. по [карточке Президентской библиотеки](https://www.prlib.ru/item/1395513). Хеши PDF и TXT, границы 612 строк реестра и хеши импортов собраны в [снимке](snapshot.json). TXT сверен с текстовым слоем всех страниц сохранённого PDF. Это проверка редакции, использованной в проекте.

SHA-256 инструкции независимого ревьюера — `449920d8a3d21cfe6c90c1a69a25e25a7d2056734882151830d78f133e069c13`. Ожидания по источнику записываются до просмотра реализации. Различаются расхождение перевода, неоднозначное чтение, недостаточность фактов, условная коллизия и несовместимость предписаний, сохраняющаяся в контексте всего акта.

## Результат проверки

Охват — 612 позиций реестра, 17 авторских проверок и 22 новых независимых заключения, включая пять сборных проверок глав. В проверенных делах безусловного противоречия самого текста не установлено. Фактические обстоятельства, полнота судебной практики и все возможные юридические квалификации остаются за пределами этого вывода.

**Исправлена композиция частей 1 и 2 статьи 98.** Расчёт препятствия по ч. 1 принимал факт действующего мандата, но не принимал сведения о снятии неприкосновенности палаты в этом деле. Слова частей сохранены в отдельных формулах. [Совместное правило](../../constituion-rf/chapter-05/Parliament.lean#L140) теперь учитывает стадию представления, палату и действие положительного решения для конкретных лица, дела, меры и момента. Действие решения устанавливается по материалам дела. В проверенном случае при отсутствии судебного решения снятие препятствия по ст. 98 совместимо с запретом ареста по ст. 22.2. [Контрпример и перепроверка на итоговом хеше](reviewers/chambers.md).

**Спорные чтения с разными исходами.** В ст. 34.2 модель рассматривает монополизацию и недобросовестную конкуренцию как самостоятельные цели. Ревьюер сравнил исход для одной цели с совокупным прочтением союза «и». В ст. 81.2 модель проверяет исключение отдельно для каждого прежнего гражданства. Если условия выполнены для одного из двух прежних гражданств, результат отличается от чтения исключения как относящегося ко всему лицу. Для ст. 125.2.б проверена зависимость исхода от того, на какие акты распространяется оговорка о предмете ведения. [Ст. 34](reviewers/social.md) · [Ст. 81](reviewers/presidency.md) · [Ст. 125](reviewers/courts.md).

**Внешние предпосылки.** Ст. 24.2 требует обосновать связь запрошенной записи с компетенцией адресата. Для ст. 76.5–6 противоречие между двумя изолированными прочтениями выводится при условии единственности применимого акта для одного спорного вопроса. Включение ч. 6 как специальной нормы допускает совместную оценку. [Ст. 24](reviewers/civil.md) · [Ст. 76](reviewers/ch03.md).

В чистой копии с Lean 4.19.0 проверены 307 именованных теорем проекта и 33 регрессионные проверки. Из 307 теорем 284 свободны от аксиом, десять используют propext, тринадцать используют propext и Quot.sound. Семь штатных наборов обнаружили 119 из 119 одиночных подмен. Локальные эксперименты отдельных ревьюеров описаны по участкам и могут повторять штатные проверки. [Журнал чистой сборки](clean-build.log).

[Начальный снимок](initial-snapshot.json) фиксирует состояние до исправления ст. 98. [Итоговый снимок](snapshot.json) содержит полные хеши, на которых закрыты замечания, включая перепроверку прямого импорта Parliament в главе 4. Первоначальные авторские отчёты сохранены со своими исходными хешами.

## Карта участков

| ID | Родитель и основной участок | Модуль | Исполнитель перевода | Связи для сверки |
|---|---|---|---|---|
| pre | Преамбула | Framing (Preamble) | author_pre | 1–3 |
| ch01 | Глава 1, 1–16 | ChapterOne, Constitution, ChapterOneChecks | author_ch01 | 65, 76, 79, 132, 135 |
| civil | Глава 2, 17–32 | ChapterTwo/Civil | author_civil | 3, 56 |
| social | Глава 2, 33–48 | ChapterTwo/Social | author_social | 7, 56 |
| justice | Глава 2, 49–64 | ChapterTwo/Justice | author_justice | 23, 34, 40, 46–54, 135 |
| fed | Глава 3, 65–70 | Federation | author_fed | 5, 102, 137 |
| powers | Глава 3, 71–79.1 | Federation | author_powers | 4, 5, 15, 125 |
| presidency | Глава 4, 80–84 | President | author_presidency | 95, 102–103, 110–112 |
| presidentialacts | Глава 4, 85–93 | President | author_presidentialacts | 102, 109, 125 |
| chambers | Глава 5, 94–103.1 | Parliament | author_chambers | 65, 83, 93 |
| legislation | Глава 5, 104–109 | Parliament | author_legislation | 84, 111–112, 117, 134–136 |
| ch06 | Глава 6, 110–117 | Government | author_ch06 | 83, 103, 109 |
| courts | Глава 7, 118–128 | Judiciary | author_courts | 83, 95, 102, 107–108 |
| prosecutors | Глава 7, 129 | Judiciary | author_prosecutors | 83, 102 |
| ch08 | Глава 8, 130–133 | Municipal | author_ch08 | 12, 72 |
| ch09 | Глава 9, 134–137 | Amendments | author_ch09 | 64, 65, 95, 104, 108 |
| transition | Раздел второй, п. 1–9 | Framing (Transitional) | author_transition | 22, 91, 95, 98 |

Для глав 2, 3, 4, 5 и 7 предусмотрены отдельные сборные проверки ch02–ch05 и ch07.

## Итог по участкам

| Участок | Отчёт автора | Ревьюер и вердикт | Ожидания до чтения Lean | SHA-256 модулей и импортов (префиксы) |
|---|---|---|---|---|
| pre | [author_pre](authors/pre.md) | [review_pre · принят в границах заключения](reviewers/pre.md) | [Ожидания](expectations/pre.md) | Framing 88f7d602ce |
| ch01 | [author_ch01](authors/ch01.md) | [updated_ch01 · принят в границах заключения](reviewers/ch01.md) | [Ожидания](expectations/ch01.md) | ChapterOne efe01cdce7, ChapterOneChecks 823f58d0d4, Constitution 6c3f0b0bbf |
| civil | [author_civil](authors/civil.md) | [review_civil · принят в границах заключения](reviewers/civil.md) | [Ожидания](expectations/civil.md) | Civil 84fe8f0c43 |
| social | [author_social](authors/social.md) | [updated_social · принят в границах заключения](reviewers/social.md) | [Ожидания](expectations/social.md) | Social 7afd9d5e92 |
| justice | [author_justice](authors/justice.md) | [updated_justice · принят в границах заключения](reviewers/justice.md) | [Ожидания](expectations/justice.md) | Justice e9bb7d1080 |
| ch02 | [author_civil](authors/civil.md), [author_social](authors/social.md), [author_justice](authors/justice.md) | [updated_ch02 · принят в границах заключения](reviewers/ch02.md) | [Ожидания](expectations/ch02.md) | Checks bf2eaaa95b, Civil 84fe8f0c43, Justice e9bb7d1080, Social 7afd9d5e92 |
| fed | [author_fed](authors/fed.md) | [updated_fed · принят в границах заключения](reviewers/fed.md) | [Ожидания](expectations/fed.md) | Federation 22ed34d506 |
| powers | [author_powers](authors/powers.md) | [updated_powers · принят в границах заключения](reviewers/powers.md) | [Ожидания](expectations/powers.md) | Federation 22ed34d506 |
| ch03 | [author_fed](authors/fed.md), [author_powers](authors/powers.md) | [updated_ch03 · принят в границах заключения](reviewers/ch03.md) | [Ожидания](expectations/ch03.md) | Federation 22ed34d506 |
| presidency | [author_presidency](authors/presidency.md) | [updated_presidency · принят в границах заключения](reviewers/presidency.md) | [Ожидания](expectations/presidency.md) | Parliament 56e02b2897, President 7fde11357a |
| presidentialacts | [author_presidentialacts](authors/presidentialacts.md) | [updated_presidentialacts · принят в границах заключения](reviewers/presidentialacts.md) | [Ожидания](expectations/presidentialacts.md) | Parliament 56e02b2897, President 7fde11357a |
| ch04 | [author_presidency](authors/presidency.md), [author_presidentialacts](authors/presidentialacts.md) | [updated_ch04 · принят в границах заключения](reviewers/ch04.md) | [Ожидания](expectations/ch04.md) | Parliament 56e02b2897, President 7fde11357a |
| chambers | [author_chambers](authors/chambers.md) | [updated_chambers · принят в границах заключения](reviewers/chambers.md) | [Ожидания](expectations/chambers.md) | Parliament 56e02b2897 |
| legislation | [author_legislation](authors/legislation.md) | [updated_legislation · принят в границах заключения](reviewers/legislation.md) | [Ожидания](expectations/legislation.md) | Parliament 56e02b2897 |
| ch05 | [author_chambers](authors/chambers.md), [author_legislation](authors/legislation.md) | [updated_ch05 · принят в границах заключения](reviewers/ch05.md) | [Ожидания](expectations/ch05.md) | Parliament 56e02b2897 |
| ch06 | [author_ch06](authors/ch06.md) | [updated_ch06 · принят в границах заключения](reviewers/ch06.md) | [Ожидания](expectations/ch06.md) | Government 825a1527c3 |
| courts | [author_courts](authors/courts.md) | [updated_courts · принят в границах заключения](reviewers/courts.md) | [Ожидания](expectations/courts.md) | Judiciary fc7001f7ed |
| prosecutors | [author_prosecutors](authors/prosecutors.md) | [updated_prosecutors · принят в границах заключения](reviewers/prosecutors.md) | [Ожидания](expectations/prosecutors.md) | Judiciary fc7001f7ed |
| ch07 | [author_courts](authors/courts.md), [author_prosecutors](authors/prosecutors.md) | [updated_ch07 · принят в границах заключения](reviewers/ch07.md) | [Ожидания](expectations/ch07.md) | Judiciary fc7001f7ed |
| ch08 | [author_ch08](authors/ch08.md) | [updated_ch08 · принят в границах заключения](reviewers/ch08.md) | [Ожидания](expectations/ch08.md) | Municipal 9896d1169b |
| ch09 | [author_ch09](authors/ch09.md) | [updated_ch09 · принят в границах заключения](reviewers/ch09.md) | [Ожидания](expectations/ch09.md) | Amendments 9050bc97f3, Parliament 56e02b2897 |
| transition | [author_transition](authors/transition.md) | [updated_transition · принят в границах заключения](reviewers/transition.md) | [Ожидания](expectations/transition.md) | Framing 88f7d602ce |
