---

## People's Assessors Law | Rights, Duties, Administration and Guarantees

[People's Assessors Law of the PRC](https://www.court.gov.cn/shenpan/xiangqing/94492.html) (`cn_02_044`, adopted, promulgated and effective 2018-04-27). [Semantic module](../../../../CnLaw/Semantics/Constitutional/PeopleAssessors/RightsManagementAndGuarantees.lean) `CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees`, namespace `CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees`.

| Provision | Executable Model and Verified Conclusion | Public Theorems |
| --- | --- | --- |
| Art. 1 | Three conjunctive legislative purposes: guaranteeing citizen trial participation, promoting judicial fairness, and enhancing judicial credibility. | `art1_purpose_iff` |
| Art. 2 | Citizen right and duty to serve as assessor, plus equal rights with judges unless otherwise provided by statute. | `art2_equal_status_iff` |
| Art. 3 | Conjunctive checks for the three listed rights in para. 1 (participation, independent opinion, performance guarantees) and four duties in para. 2 (faithful duty, trial confidentiality, judicial etiquette, judicial image). | `art3_rights_and_duties_iff` |
| Art. 4 | Legal protection for lawful participation (para. 1), court duty to safeguard performance (para. 2), and employer or grassroots self-governing organization duty to safeguard participation (para. 3). | `art4_protection_duties_iff` |
| Art. 12 | Standing committee appointment triggers the mandatory public oath of office organized jointly by the basic court and judicial administration. | `art12_public_oath_iff` |
| Art. 17 | Statutory standing asymmetry for requesting an assessor panel at first instance: criminal defendant, civil plaintiff or defendant, and administrative plaintiff only (administrative defendants and criminal non-defendants lack standing), subject to court discretion. | `art17_party_application_asymmetry` |
| Art. 18 | Recusal of participating assessors applies statutory judicial-recusal rules. | `art18_recusal_iff` |
| Art. 20 | Presiding judge's guidance, prompt, and deliberation explanation duties must not interfere with an assessor's independent judgment. | `art20_presiding_guidance_iff` |
| Art. 24 | Exact `count <= cap` boundary once a court determines and publicly announces an annual case cap; unannounced or undetermined caps stay non-established. | `art24_annual_case_cap_iff` |
| Art. 25 | Joint daily administration and planned training by basic courts and judicial administrations, paired with assessors' duty to attend training. | `art25_management_and_training_iff` |
| Art. 26 | Commendation and reward under relevant rules for assessors with notable trial achievements or other outstanding deeds. | `art26_commendation_iff` |
| Art. 28 | Personal and residential safety protection, anti-retaliation prohibition, and legal-liability trigger for retaliation/framing, insult/defamation, or violent infringement against assessors or close relatives. | `art28_security_and_liability_iff` |
| Art. 29 | Prohibition against direct or disguised deduction of wages, bonuses, or welfare during trial participation, and basic court's timely correction-opinion duty upon breach. | `art29_employer_protection_iff` |
| Art. 30 | Court allowances by actual working days (`days > 0`) plus reimbursement of travel, meal, and related expenses incurred for trials. | `art30_allowance_and_expense_iff` |
| Art. 31 | Inclusion of allowances and necessary institutional expenses in operating budgets guaranteed by corresponding government treasuries, with implementing rules formulated jointly by the SPC, Ministry of Justice, and Ministry of Finance. | `art31_funding_and_rules_iff` |
| Art. 32 | Exact Gregorian `2018-04-27` commencement boundary and simultaneous repeal of the `2004-08-28` NPCSC Decision, failing closed on missing or invalid calendar dates. | `art32_commencement_and_repeal_boundary`, `art32_in_force_iff` |

### Provision-to-Rule Verification (NormVerify) Status

All 16 articles in this module are registered in `scripts/norm_verify_registrations/cn_02_044.json` (projecting 26 faithful records out of 29 corresponding records in `CnLawNational.N.Constitutional.S044`, while preserving 100% verbatim text mappings across all 16 articles):

- **Complete verification** (11 articles): Arts. 1–4, 12, 17, 18, 20, 24, 29, and 30 pass full verbatim text mapping and typed projection verification.
- **Honestly reported as partial** (5 articles due to upstream modality/actor defects or structured-field omissions):
  - **Art. 25(1)**: Upstream extraction assigns `.power` to mandatory `"负责"` responsibility; para. 2 records are verified while para. 1 stays as an unprojected verbatim text mapping.
  - **Art. 26**: Upstream extraction places the commended recipient (`"对于……的人民陪审员"`) into `who`; kept as an unprojected verbatim text mapping.
  - **Art. 28(2)**: Upstream extraction places the passive offender (`"对报复陷害……的"`) into `who`; para. 1 records are verified while para. 2 stays as an unprojected verbatim text mapping.
  - **Art. 31**: Upstream structured fields omit `"列入人民法院和司法行政机关业务经费"`; the projection narrows to the extracted clauses while leaving the budget-inclusion phrase unprojected.
  - **Art. 32**: Upstream structured fields omit `"2004年8月28日第十届全国人民代表大会常务委员会第十一次会议通过的"`; the repeal projection narrows while leaving the adoption-session phrase unprojected.
