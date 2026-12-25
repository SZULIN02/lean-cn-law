---

## 人民陪审员法｜权利义务、履职管理与经费保障

[《中华人民共和国人民陪审员法》](https://www.court.gov.cn/shenpan/xiangqing/94492.html)（`cn_02_044`，2018-04-27 通过、公布并施行）。[语义模块](../../../CnLaw/Semantics/Constitutional/PeopleAssessors/RightsManagementAndGuarantees.lean) `CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees`，命名空间 `CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees`。

| 条款 | 模型与可核验结论 | 公开定理 |
| --- | --- | --- |
| 第 1 条 | 保障公民依法参审、促进司法公正、提升司法公信三项立法目的合取结构。 | `art1_purpose_iff` |
| 第 2 条 | 公民依法担任陪审员的权利义务，以及依法产生并参审时除法律另有规定外同法官享有同等权利。 | `art2_equal_status_iff` |
| 第 3 条 | 第 1 款参加审判、独立发表意见、获得履职保障三项明列权利与第 2 款忠实履职、保守秘密、注重礼仪、维护形象四项义务分别合取核验。 | `art3_rights_and_duties_iff` |
| 第 4 条 | 依法参审受法律保护（第 1 款）、人民法院保障履职（第 2 款）及所在单位或基层群众性自治组织保障参审（第 3 款）。 | `art4_protection_duties_iff` |
| 第 12 条 | 经人大常委会任命触发公开就职宣誓义务，由基层人民法院会同司法行政机关组织。 | `art12_public_oath_iff` |
| 第 17 条 | 一审当事人申请参审资格不对称：仅限刑事被告人、民事原被告、行政原告，行政被告与刑事非被告人不享有本条申请权；法院保留裁量决定权。 | `art17_party_application_asymmetry` |
| 第 18 条 | 参审人民陪审员具备审判人员法定回避事由时适用审判人员回避规定。 | `art18_recusal_iff` |
| 第 20 条 | 审判长履行指引提示与评议解释说明义务的同时不得妨碍陪审员独立判断。 | `art20_presiding_guidance_iff` |
| 第 24 条 | 法院公告年度参审案件数量上限后的 `count ≤ cap` 精确边界；未定上限保持未决。 | `art24_annual_case_cap_iff` |
| 第 25 条 | 基层法院会同司法行政机关负责日常管理与有计划培训，陪审员按要求参训。 | `art25_management_and_training_iff` |
| 第 26 条 | 审判工作有显著成绩或有其他突出事迹的人民陪审员依照有关规定给予表彰和奖励。 | `art26_commendation_iff` |
| 第 28 条 | 人身和住所安全受法律保护、禁止打击报复，以及报复陷害、侮辱诽谤、暴力侵害三类行为的法律责任触发。 | `art28_security_and_liability_iff` |
| 第 29 条 | 参审期间所在单位不得直接或变相克扣工资、奖金及其他福利待遇，违禁时基层法院应当及时提出纠正意见。 | `art29_employer_protection_iff` |
| 第 30 条 | 参审期间按实际工作日（大于 0）给予补助，并对参审支出的交通、就餐等费用给予补助。 | `art30_allowance_and_expense_iff` |
| 第 31 条 | 补助与必需开支列入业务经费由相应政府财政保障，具体办法由最高法、司法部会同财政部制定。 | `art31_funding_and_rules_iff` |
| 第 32 条 | 以精确公历日期刻画 2018-04-27 公布施行日及 2004-08-28 决定同步废止边界，日期缺失或非法公历日期均保持未决。 | `art32_commencement_and_repeal_boundary`、`art32_in_force_iff` |

### 逐条原文—规则机器核验（NormVerify）说明

本模块全部 16 条已接入独立核验登记 `scripts/norm_verify_registrations/cn_02_044.json`（核验 `CnLawNational.N.Constitutional.S044` 对应 29 条抽取记录中的 26 条忠实记录，保留全部 16 条 100% 逐字原文字符映射）：

- **完整核验**（11 条）：第 1 至 4、12、17、18、20、24、29、30 条全部通过逐字原文映射与类型化投影校验。
- **诚实标记为部分核验**（5 条，源于上游抽取模态/主体缺陷或结构字段省略）：
  - 第 25 条第 1 款：上游记录将“由基层人民法院会同司法行政机关负责”标为权限（`.power`）而非义务，第 2 款两句正常核验，第 1 款保留无投影原文字符映射。
  - 第 26 条：上游记录将“对于……”受表彰对象置入主体字段 `who`，保留无投影原文字符映射。
  - 第 28 条第 2 款：上游记录将“对报复陷害……”被动追责对象置入主体字段 `who`，第 1 款两句正常核验，第 2 款保留无投影原文字符映射。
  - 第 31 条：上游结构字段省略“列入人民法院和司法行政机关业务经费”，已收窄带投影映射并将省略短语单独无投影映射。
  - 第 32 条：上游结构字段省略“2004年8月28日第十届全国人民代表大会常务委员会第十一次会议通过的”，已收窄带投影映射并将通过信息单独无投影映射。
