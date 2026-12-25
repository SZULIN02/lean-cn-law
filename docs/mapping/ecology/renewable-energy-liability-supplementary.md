---

## 可再生能源法 · 法律责任与附则（第 28 至 33 条）

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 [`CnLaw.Semantics.Ecology.RenewableEnergy.LiabilityAndSupplementary`](../../../CnLaw/Semantics/Ecology/RenewableEnergy/LiabilityAndSupplementary.lean)，命名空间 `CnLaw.Semantics.Ecology.RenewableEnergy.LiabilityAndSupplementary`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 28 条 | `evaluateOfficialLiability` · `art28_official_liability_iff` | 能源管理部门及其他有关部门在监督管理工作中违反本法，存在不依法作出行政许可决定、发现违法行为不予查处或其他不依法履职行为之一，即触发责令改正与对责任人员给予行政处分；另须构成犯罪方触发刑事责任。 |
| 第 29 至 31 条 | `evaluateEconomicLossPenalty` · `art29_to_31_penalty_iff`、`art29_grid_penalty_iff`、`art31_petroleum_penalty_iff`、`art29_to_31_zero_loss_rejects_positive_fine` | 电网企业（第 29 条）、燃气/热力管网经营企业（第 30 条）或石油销售企业（第 31 条）违反对应强制接收或纳入义务并造成经济损失的，承担赔偿责任并由对应监管机关责令限期改正；拒不改正的处经济损失额一倍以下罚款（1000 分损失下 1000 分合规、1001 分超限；损失额为 0 分时任何正数罚款均超限）。 |
| 第 32 条 | `art32DefinitionsRule` · `art32_definitions_iff` | 分别刻画生物质能、可再生能源独立电力系统、能源作物与生物液体燃料四项法定用语的构成要件。 |
| 第 33 条 | `art33CalendarPhases` · `art33_calendar_partition_iff` | 校验公历日期合法性并互斥划分 2006 年 1 月 1 日前的未施行期、2006 年 1 月 1 日至 2010 年 3 月 31 日的原版施行期及 2010 年 4 月 1 日起的 2009 修正版施行期（非法日期如 2006 年 2 月 29 日一律拒绝）。 |

本模块全部 6 条已完成逐条原文—规则机器核验（NormVerify）投影。上游抽取注记：第 28 条上游记录遗漏句首 53 字及第（一）至（三）项全部正文（共 94/171 实质字符未入引文），本模块对全条与三项列举建立完整逐字映射并仅对上游主干引文声明投影；第 28 至 31 条上游记录在范围字段填入责任类别标签；第 32 条五条记录均挂于父款路径而未拆分子项路径。
