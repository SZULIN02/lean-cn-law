## 数据出境的人数门槛：三条线、临界值与两种读法

[促进和规范数据跨境流动规定](https://www.cac.gov.cn/2024-03/22/c_1712776611775634.htm)（2024年3月22日公布并施行）第五条第四项、第七条、第八条，对照[网络数据安全管理条例](https://www.gov.cn/zhengce/content/202409/content_6977766.htm)（2025年1月1日施行）第三十五条、第三十七条，以及[数据出境安全评估办法](https://www.cac.gov.cn/2022-07/07/c_1658811536396503.htm)第四条、[个人信息出境标准合同办法](https://www.cac.gov.cn/2023-02/24/c_1678884830036813.htm)第四条。[模型](../../../CnLaw/Semantics/Economic/DataExport/Thresholds.lean)只算人数与三条分支。数据量、数据种类、境外接收方、自贸区负面清单和单独同意由外部核实。

- 第五条第四项、第七条第二项、第八条。人数分段为不满十万、十万至一百万、一百万以上，敏感另设一万线。"以上"含本数依《民法典》第一千二百五十九条；`atLeast_iff_not_lessThan` 与 `boundary_inclusive` 证明两侧互补，`regime2024_exhaustive` 证明三段穷尽且互不重叠。`regime2024_assessment_iff`、`regime2024_exempt_iff`、`regime2024_standardContract_iff` 分别给出三条分支的充要条件。
- 第七条第一项。关键信息基础设施运营者向境外提供个人信息或者重要数据，一律申报评估，不进入人数分段（`regime2024_assessment_iff` 的 `ciio` 分支）。
- 条例第三十七条第二句、2024年规定第二条。未被主管部门告知或者公开发布为重要数据的，不按重要数据申报（`important_data_requires_notice`）。是否属重要数据作为输入，不由模型认定。
- 临界值。`boundary_exempt_99999`、`boundary_contract_100000`、`boundary_contract_999999`、`boundary_assessment_1000000` 分别固定四段；`boundary_sensitive_exempt_9999`、`boundary_sensitive_assessment_10000` 固定敏感线。`one_person_cost_cliff` 把一人之差换算成 10 个工作日与 45 个工作日的差别（2023年办法第七条、2022年办法第十二条）。
- 2022年办法第四条与2024年规定的差异。`superseded_zone` 证明结论不同的情形恰为十万至一百万、以及出境不足十万但持有达一百万两段；`shift_at_900k`、`held_million_export_small` 各给一例，`unchanged_at_million` 说明一百万线未变。
- 第五条第四项末句与第八条末句。`regime2024` 与 `regime2024Separate` 分别对应"第五条优先"与"第八条优先"两种读法，`sensitive_readings_disagree` 证明二者在五千名敏感个人信息上结论相反，`sensitive_absorption_zone` 给出完整分歧区间。两种读法都标为 `admissibleOpen`，不据此认定违法或免责。
- 计算窗口。`year_reset_window` 证明连续两年各 999,999 人不触发评估，同一合计数在单一年度内触发；`single_year_monotone` 说明单年度内门槛单调，空当来自"当年1月1日"的窗口，而非分段本身。

以上定理都在 `CnLaw.Semantics.DataExport` 命名空间，公理依赖经 `#print axioms` 核对，仅 `propext` 与 `Quot.sound`。