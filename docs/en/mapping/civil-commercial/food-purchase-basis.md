## Which price counts when the same food is bought twice?

Module CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodPurchaseBasis, namespace CnLaw.Semantics.FoodPurchaseBasis

A buyer pays CNY 120 and CNY 180 for one unit each in a short period and seeks separate calculations against the same seller in one suit. Assume the other liability requirements are met. If personal or household consumption is established and no evidence proves prior knowledge, the total paid is CNY 300. If knowledge is proved for both purchases and the court finds only one unit reasonable, the quantity alone cannot identify which payment counts. Reordering the records leaves that question open.

The [SPC Interpretation on Punitive Damages Disputes Involving Food and Drugs](https://www.court.gov.cn/zixun/xiangqing/440841.html) (Fa Shi [2024] No. 9) was promulgated on 21 August 2024. Under Article 19 it took effect on 22 August and applies to civil cases still awaiting final judgment after commencement. It excludes cases already final before commencement where a party seeks retrial or retrial is ordered under trial supervision. Applicability is checked externally.

The [model](../../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/FoodPurchaseBasis.lean) covers tenfold price claims under [Food Safety Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_6bff4ef87291497fa72949e1fc88efb5.html) (third amendment, 2025), Article 148(2). Production of noncompliant food or knowing sale is established. Harmless and nonmisleading label or instruction defects alone and malicious fabrication are excluded. Records cover a single purchase or an externally established short period for one buyer. They are complete and deduplicated, with each purchase in one suit and the full amount claimed for the current group in that suit. Proof status for knowledge at purchase is uniform within the group. Mixed stages require separate review.

| Interpretation | Boundary | Theorems |
| --- | --- | --- |
| Arts. 1, 12–14 | For every input, the registered model passes the evidence and purchase records unchanged to the assessment function. The four outcome tests below apply directly to the registered model. | `expected_eq_assess` |
| Arts. 1, 12(3) | The producer or operator alleging knowledge bears the burden. An unfinished assessment stays pending, as does unresolved household use when knowledge is unproved. With knowledge unproved and personal or family use excluded, only the Article 1 route is excluded. | `pending_iff`, `outside_iff` |
| Art. 1(1)–(2) | For established household use without proof of knowledge, sum payments in the same group and suit. Any missing payment leaves the amount unknown. Zero is distinct. One extra fen increases a two-payment total by one fen. | `actual_iff`, `missing_iff`, `paid_sum`, `cent_step` |
| Arts. 12(1)–(2), 13, 14(1)–(2) | With knowledge proved, report the current quantity and its minimum with the court's figure, leaving the latter result unknown if the figure is missing. A request for separate calculations matters only with multiple purchases in this suit. Another suit is flagged independently. | `reasonable_iff`, `single` |
| Arts. 13–14 | A different food or defendant has no effect. Resetting the limit for two purchases each reaching it overcounts. Separate calculations and another suit can coexist. That suit adds no units to the current claim. | `unrelated`, `no_reset`, `parallel_suits` |
| Arts. 1, 12, 13 | Two differently priced single units have a known total. With knowledge proved and one unit allowed, the two individual payments differ. | `unequal_prices` |
| Arts. 1(2), 12(1) | Match the phrases “以其实际支付价款为基数” and “在合理生活消费需要范围内” to the actual payment and reasonable quantity routes at the registered entry point. One unit with payment and limit unknown serves only as an example. | `routes_match` |
| Arts. 12(2), 13 | For two purchases in one suit, an unresolved request for separate calculations leaves the duty to aggregate unresolved. A missing limit and a zero limit give different results. | `unresolved_split` |

Pending review records incomplete evidence about knowledge or required household use. If knowledge is unproved and household use is ruled out, only the Article 1 route falls outside scope. Neither status is a disposition listed by the Interpretation.

The court determines the scope of reasonable consumption and the corresponding quantity case by case. It may consider shelf life, ordinary consumption habits and, across suits, purchase frequency. The limit is the maximum countable in this suit, expressed in the same units as the purchases. An unresolved limit differs from a finding of zero.

For example, suppose an earlier suit covered two units and the court allows one more in this suit. Enter one even if three units were reasonable for the whole period. The model neither resets nor deducts quantities automatically. It reuses the [split purchase model](food-split-quantity.md) to total units and leaves price selection, the statutory floor, refunds and the final award open.
