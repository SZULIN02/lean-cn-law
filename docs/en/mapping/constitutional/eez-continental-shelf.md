## Approvals for foreign activities and biological-resource conservation in the exclusive economic zone and on the continental shelf

PRC Law on the Exclusive Economic Zone and the Continental Shelf, adopted, promulgated and effective on 1998-06-26 under Article 16. [Statute](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019568.shtml) · [Presidential Order and text](https://www.mfa.gov.cn/web//wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hyfxzhxfl/202303/P020230313590134788658.pdf)

Module `CnLaw.Semantics.Constitutional.EEZContinentalShelf.Approval`, namespace `CnLaw.Semantics.EEZContinentalShelf`.

Under `actor_iff`, Articles 5(1), 7 and 9 cover international organizations, foreign organizations and foreign individuals; `review_bounds` separates an inapplicable provision, an unresolved trigger and compliance evaluation once triggered. Article 5(2) models the competent PRC authority's power to take necessary conservation and management measures protecting EEZ biological resources against over-exploitation.

| Provision | Public theorem | Rule and boundary |
| --- | --- | --- |
| Arts. 5, 7, 9 | `actor_iff`, `review_bounds` | The three foreign-approval provisions apply to international organizations, foreign organizations and foreign individuals; a negated trigger yields outside-scope (without granting permission), while an undetermined trigger remains unresolved regardless of approval documents. |
| Art. 5 para. 1 | `fishery_satisfied_iff`, `fishery_unsatisfied_iff` | Entry into China's EEZ for fisheries activities requires approval by the competent PRC authority, compliance with PRC laws and regulations, and compliance with treaties and agreements between China and the countries concerned; negation of any one requirement defeats compliance, while undetermined treaty compliance with none negated remains undetermined. |
| Art. 5 para. 2 | `bioConservation_iff`, `bioConservation_non_biological_excluded` | The competent PRC authority is empowered to take necessary conservation and management measures in the EEZ to ensure biological resources are not endangered by over-exploitation; negation of any requirement (such as targeting non-biological resources) excludes authority under this paragraph. |
| Art. 7 | `resources_required_iff` | Exploration or exploitation of natural resources in the EEZ or on the continental shelf, or drilling on China's continental shelf for any purpose, independently triggers competent-authority approval and compliance with PRC laws and regulations. |
| Art. 9 | `research_satisfied_iff`, `research_unsatisfied_iff` | Marine scientific research in either the EEZ or the continental shelf triggers parallel duties of competent-authority approval and compliance with PRC laws and regulations; absence of approval or breach of domestic law defeats compliance. |
| Arts. 7 and 9 | `scientific_drilling` | Scientific drilling on the continental shelf triggers both Article 7 and Article 9. Whether one approval document covers both activities requires separate verification and does not imply a two-document requirement. |

Actor identity, maritime zone, activity classification, approval scope and applicable treaties are supplied as external factual inputs. Evaluate distinct work sites separately without merging facts across locations.
