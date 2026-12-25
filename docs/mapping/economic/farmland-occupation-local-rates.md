## 耕地占用税的地区税额、调幅、搬迁免征、补缴与其他农用地

[《中华人民共和国耕地占用税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193037/content.html)（2018-12-29 通过，2019-09-01 施行，`cn_05_053`）。模块 `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates`，命名空间 `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第3条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 面积按有理数输入。分母或税额为零不作普通计税，固定税额下按实际面积成比例计征。 | `charge_unavailable`, `exact_charge`, `proportional_area` |
| [第4条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 第1款分母零待核，一、二、三亩等号各属前一档，超过三亩才进最后一档。第2款核验省级人民政府在法定幅度内提出、同级人大常委会决定、报全国人大常委会和国务院备案以及省级平均税额不低于附表底线；附表底线为零时失败关闭，低于底线时合规否定，任一程序要件待核时合规待核。 | `band_unavailable`, `band_boundaries`, `above_three`, `provincialRateAdoption_unavailable`, `provincialRateAdoption_compliant_iff`, `provincialRateAdoption_below_floor_negated`, `provincialRateAdoption_procedure_undetermined` |
| [第5条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 人均半亩本身不入围。可增部分的上限含等号，超一分即失败。 | `uplift_unavailable`, `uplift_iff`, `half_mu_excluded`, `uplift_cap` |
| [第7条第3款](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 经批准搬迁的免征面积与减半面积之和等于实际面积，仅超原宅基地部分适用减半。 | `relocation_partition`, `relocation_full_iff`, `relocation_excess` |
| [第8条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 用途改变后仍享有优惠则不触发本条。优惠待核时不能自动补缴。 | `supplemental_iff`, `changed_use_pending` |
| [第12条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean) | 第1、3款明列园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂及其他农用地七类地类，非农业建设应纳税而建设直接为农业生产服务的生产设施恒定不缴税。第2款降低幅度以第4条第2款当地适用税额为基准且不超过百分之五十，误用第5条上调后基数会导致误判。 | `otherAgLandCategories_count`, `otherAgLandPayable_iff`, `otherAgLandPayable_negated_iff`, `direct_ag_facility_not_payable`, `otherAgLandPayable_undetermined_propagates`, `reduction_unavailable`, `reduction_limits`, `wrong_basis` |

所引原文均对齐权威通过版本日 `2018-12-29` 并接入逐条原文—规则机器核验（NormVerify）类型化投影。第4条用相同单位的分子、分母表示人均亩数，返回每平方米的幅度端点（分），分母为零返回待定；第5条和第12条第2款共用按第4条第2款依法确定的正数基准。第4条（第1款四项子目与第2款末句）和第5条（末句程序转致）存在上游逐条规范抽取的引文截断，模块已保留完整官方原文字符映射且不伪造未抽取句段的投影。

第3条一般计税及第7条第3款搬迁面积用相同分母的平方米数，精确值按所示比例解释。搬迁限规定用地标准以内经批准搬迁的农村居民新建自用住宅，不含另有全免的情形。第8条只核补缴触发条件，未计算补缴差额。
