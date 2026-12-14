# Data export: three headcount thresholds, their boundaries, the calendar-year reset and sensitive-data absorption

The model rests on the [Provisions on Promoting and Regulating Cross-Border Data Flows](https://www.cac.gov.cn/2024-03/22/c_1712776611775634.htm) (CAC Order No. 16, published and effective 22 March 2024, 14 articles), Articles 5(4), 7(2) and 8, read together with the [Regulations on the Administration of Network Data Security](https://www.gov.cn/zhengce/content/202409/content_6977766.htm) (State Council Order No. 790, effective 1 January 2025), Articles 35 and 37, the [Measures for Security Assessment of Data Exports](https://www.cac.gov.cn/2022-07/07/c_1658811536396503.htm) (Order No. 11, effective 1 September 2022), Articles 4 and 12, and the [Measures for Standard Contracts for Personal Information Exports](https://www.cac.gov.cn/2023-02/24/c_1678884830036813.htm) (Order No. 13, effective 1 June 2023), Articles 4 and 7. Counts are persons. The model does not address data volume, data categories or the recipient's jurisdiction.

Article 13 of the 2024 Provisions gives them precedence where the 2022 and 2023 Measures differ, so only the 2024 thresholds are current. The older thresholds appear here solely for comparison.

## Current thresholds

For an operator that is not a critical information infrastructure operator (CIIO) and whose export contains no important data:

- fewer than 100,000 non-sensitive personal information subjects in the calendar year: exempt from assessment, standard contract and certification (Article 5(4));
- 100,000 or more but fewer than 1,000,000: standard contract or certification (Article 8);
- 1,000,000 or more, or 10,000 or more sensitive subjects: security assessment (Article 7(2)).

A CIIO exporting any personal information or important data always files for assessment (Article 7(1)); Article 5(4) does not apply to it. Important data follows the same path (Article 7(2), Regulations Article 37), except that data neither notified nor publicly listed as important need not be filed as such (Regulations Article 37, second sentence; 2024 Provisions Article 2).

"以上" includes the stated number and "不满" excludes it, per Article 1259 of the Civil Code. The model proves the two readings are exact complements, so the three bands neither overlap nor leave a gap (`atLeast_iff_not_lessThan`, `boundary_inclusive`, `regime2024_exhaustive`).

## Boundary values

| Cumulative exports in the year | Branch | Theorem |
| --- | --- | --- |
| 99,999 non-sensitive | exempt | `boundary_exempt_99999` |
| 100,000 non-sensitive | standard contract or certification | `boundary_contract_100000` |
| 999,999 non-sensitive | standard contract or certification | `boundary_contract_999999` |
| 1,000,000 non-sensitive | assessment | `boundary_assessment_1000000` |
| 9,999 sensitive | exempt (literal reading, see below) | `boundary_sensitive_exempt_9999` |
| 10,000 sensitive | assessment | `boundary_sensitive_assessment_10000` |

The last two differ by one person and by 35 working days: filing a standard contract takes 10 working days (2023 Measures Article 7), while assessment takes 45 working days at the national level (2022 Measures Article 12), plus five working days of completeness review and seven working days for acceptance. `one_person_cost_cliff` states this formally.

## The old thresholds still circulate

Comparing the 2022 Measures Article 4 with the 2024 Provisions on the same headcount, the outcomes differ in exactly two ranges (`superseded_zone`): between 100,000 and 1,000,000 (assessment before, standard contract now; 900,000 is a concrete case, `shift_at_900k`), and below 100,000 exports where the operator holds 1,000,000 or more subjects (assessment before, exempt now, `held_million_export_small`). The 1,000,000 line is unchanged (`unchanged_at_million`). Two further changes matter: assessment results now last three years rather than two (2024 Provisions Article 9), and the counting window is the calendar year rather than the preceding year onward.

## Calendar-year reset

Two consecutive years of 999,999 exports total 1,999,998 persons and require only a standard contract in each year; the same total within one year requires assessment (`year_reset_window`). Within a single year the threshold is monotone (`single_year_monotone`), so the gap comes from the window, not from the model. Whether that gap should be closed is a policy question; how it interacts with the prohibition on splitting in Article 4(3) of the 2023 Measures is not settled by the text.

## Sensitive data absorbed by Article 5(4)

Article 5(4) counts only non-sensitive subjects. Article 8 requires a standard contract or certification for fewer than 10,000 sensitive subjects, but its final sentence defers to Articles 3, 4, 5 and 6 where they apply. Two readings follow:

- Reading A: below 100,000 non-sensitive subjects the exemption covers the whole export, whatever the sensitive count.
- Reading B: sensitive subjects are judged separately on the 10,000 line.

`regime2024` and `regime2024Separate` encode the two readings. `sensitive_readings_disagree` shows a case where they differ (5,000 sensitive subjects, no others): exempt under A, standard contract under B. `sensitive_absorption_zone` characterises the whole divergence zone. This is recorded as an `interpretiveGap` awaiting legal review, not as a proven legislative defect.

## Open questions for legal review

1. Priority between Article 5(4) and Article 8. Both readings have textual support; the model presents them side by side.
2. The calendar-year reset against the prohibition on splitting in the 2023 Measures.
3. Article 4(3) of the 2022 Measures says "100,000 persons" without "以上", unlike Article 4(2). The model reads it as "100,000 or more"; whether the wording affects earlier cases needs review.

## Where the thresholds actually live

Article 35 of the Regulations lists eight conditions under which personal information may be exported: assessment, certification, standard contract, contract necessity, cross-border HR management, legal duty, emergency, and "other conditions provided by laws, administrative regulations or the national cyberspace administration". The headcount bands are not in that list. They enter through the eighth item, which is why the 2024 Provisions can change the numbers without amending the Regulations, and why Article 13 can give them precedence.

Important data is treated separately: it must pass assessment (Regulations Article 37). Two further headcounts in the Regulations are not export branches and are outside the model: 10,000,000 persons triggers the important-data processor duties (Article 28), and 50,000,000 registered or 10,000,000 monthly active users defines a large platform (Article 62(8), with Article 45 adding cross-border duties).

## Scope and article coverage

Only headcounts and the three branches are modelled. Data volume, data categories, the recipient's jurisdiction, the free trade zone negative list (Article 6) and separate consent are out of scope. Whether data is important data is an input, not a conclusion.

| Provision | Modelled |
| --- | --- |
| 2024 Provisions Art. 2, 5(4), 7, 8, 13; Regulations Art. 35 (item 8), 37 | yes |
| 2024 Provisions Art. 3, 4, 5(1)–(3), 6, 10–12; Regulations Art. 36, 38, 28, 62(8) | no, with reasons in the Chinese note |
| 2024 Provisions Art. 9 (three-year validity) | cited for timing only |

Model and proofs: [`CnLaw/Semantics/Economic/DataExport/Thresholds.lean`](../../../CnLaw/Semantics/Economic/DataExport/Thresholds.lean)