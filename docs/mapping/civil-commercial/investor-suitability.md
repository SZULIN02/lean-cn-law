## 投资者适当性：分类靠数字、转化不对称、不匹配销售三个出口

[证券期货投资者适当性管理办法](https://www.csrc.gov.cn/csrc/c106256/c1653849/content.shtml)（证监会令第130号，2017年7月1日施行；经证监会令第177号、第202号修正）第七条至第十三条、第十五条至第二十二条、第三十六条第二款、第三十九条至第四十一条。[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/InvestorSuitability.lean)只算分类、转化门槛、分级下限、三个销售出口与罚则覆盖。风险测评、告知留痕、内控自查与处罚幅度由外部处理。

- 第七条、第十条第一款。两类投资者是互补划分，不是两张清单：`professional_or_ordinary`、`not_both`、`ordinary_iff` 固定穷尽性与互斥性。
- 第八条五个入口。前三项按身份（`status_ignores_numbers`、`status_only_not_numeric`），后两项按数字。第（四）项三要件并列：`entity_at_floor`、`entity_net_assets_one_yuan_short`、`entity_fin_assets_one_yuan_short`、`entity_experience_short` 固定 2000 万、1000 万、2 年的含本数边界；`entity_income_irrelevant` 说明法人不看收入。
- 第（五）项。自然人口径不对称：`individual_net_assets_irrelevant`、`individual_net_worth_irrelevant_witness` 说明净资产不进这个口径；`individual_assets_path`、`individual_income_path`、`individual_neither_path` 固定"或"的两条路径；`entity_finance_work_irrelevant`、`entity_senior_irrelevant` 说明工作经历与从业资格只在自然人口径里。
- 第十一条第二款。降级是单方行为：`downgraded` 只吃"书面告知"，`institutional_cannot_choose_ordinary` 说明第（一）至（三）项身份型专业投资者不在这一款范围内。
- 第十一条第三款、第十二条。升级要申请、评估与机构同意：`conversion_needs_application_and_approval`、`no_approval_no_conversion`；`conversion_asymmetric` 用同一名法人把"告知即降级"与"未获同意不升级"并列。
- 门槛方向。第（四）项严于第（一）项，`entity_professional_implies_application`、`individual_professional_years_imply_application` 证明已有资格足以申请；反向由 `application_not_professional` 反驳。第（二）项没有"从业资格"这一支，`senior_professional_cannot_apply` 给出"是专业投资者却不够转化申请"的例子。
- 第三十六条第二款末句。名录等级是下限：`catalogueFloor`、`catalogue_floor_binds`；`catalogue_floor_flips_verdict` 说明自评低一级会把"须警示"看成"可直接卖"。
- 第十八条至第二十二条。三个出口：`admission_blocks` 固定第（一）项无例外，`lowest_blocks`、`lowest_never_saved` 固定第（五）项无例外，`recommend_forbidden_request_saved` 把"主动推介禁止"与"主动要求警示后可卖"并列，`request_without_warning`、`request_without_insistence`、`admission_short_witness` 给出三种失败的走法，`objective_mismatch_forbidden` 覆盖第（四）项，`professional_recommend_not_forbidden` 划出第（三）项只管普通投资者的边界。
- 第三十九至四十一条。第二十二条被拆给两档：`art22_items_split`；兜底清单等于前两档点名的并集：`residual_covers_union`；没有罚则点名的六条由 `articles_without_penalty` 算出（第7、8、9、14、28、31条），其中第二十八条只落合同与民事责任，属待复核，不作缺陷断言。

以上定理都在 `CnLaw.Semantics.SecuritiesFunds.InvestorSuitability` 命名空间，`#print axioms` 最多只到 `propext` 与 `Quot.sound`，无 `sorry`。