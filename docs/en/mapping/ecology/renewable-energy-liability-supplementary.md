---

## Renewable Energy Law · Legal liability and supplementary provisions (Articles 28–33)

[Renewable Energy Law of the PRC](https://www.nea.gov.cn/2011-11/21/c_131260380.htm) (`cn_07_014`), amended on 2009-12-26, [amendment effective](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml) on 2010-04-01. Module [`CnLaw.Semantics.Ecology.RenewableEnergy.LiabilityAndSupplementary`](../../../../CnLaw/Semantics/Ecology/RenewableEnergy/LiabilityAndSupplementary.lean), namespace `CnLaw.Semantics.Ecology.RenewableEnergy.LiabilityAndSupplementary`.

| Article | Rule and public theorems | Effect of changing the facts |
| --- | --- | --- |
| 28 | `evaluateOfficialLiability` · `art28_official_liability_iff` | Any of the three enumerated supervisory failures (unlawful licensing decision, failure to investigate discovered violations, or other dereliction of supervision duties) triggers a rectification order and administrative sanctions for responsible personnel; criminal liability additionally requires constituting a crime. |
| 29–31 | `evaluateEconomicLossPenalty` · `art29_to_31_penalty_iff`, `art29_grid_penalty_iff`, `art31_petroleum_penalty_iff`, `art29_to_31_zero_loss_rejects_positive_fine` | Grid enterprises (Article 29), gas/heat network operators (Article 30), or petroleum sales enterprises (Article 31) breaching their respective mandatory acceptance or inclusion duties and causing economic loss incur compensation liability and a deadline rectification order; refusal to rectify triggers a fine up to one times the economic loss (at 1000 fen loss, 1000 fen is within cap and 1001 fen exceeds cap; at 0 fen loss, any positive fine exceeds the statutory ceiling). |
| 32 | `art32DefinitionsRule` · `art32_definitions_iff` | Formalizes the statutory requirements for biomass energy, independent renewable power systems, energy crops, and bio-liquid fuels. |
| 33 | `art33CalendarPhases` · `art33_calendar_partition_iff` | Validates Gregorian calendar dates and partitions pre-2006-01-01 (not in force), 2006-01-01 to 2010-03-31 (2005 original window), and 2010-04-01 onward (2009 amended edition window), rejecting invalid dates such as 2006-02-29. |

All six articles carry verified NormVerify projections for faithful upstream records. Upstream extraction notes: Article 28 drops the opening 53 characters and all three enumerated items (94 of 171 material characters) from its upstream quote, so this module maps the complete verbatim text while projecting only the upstream stem; Articles 28–31 record liability categories in upstream `scope`; Article 32 attaches all five definition records to the parent paragraph path rather than child item paths.
