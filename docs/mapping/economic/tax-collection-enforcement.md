## 税款核定、保全、强制执行、税务检查与主要罚则（`CnLaw/Semantics/Economic/Taxation/CollectionEnforcement.lean`）

[形式化模型](../../../CnLaw/Semantics/Economic/Taxation/CollectionEnforcement.lean)

模块 `CnLaw.Semantics.Economic.Taxation.CollectionEnforcement`，命名空间 `CnLaw.Semantics.Economic.Taxation`。

本专题依据《中华人民共和国税收征收管理法》（2015 年 4 月 24 日修正施行，`cn_05_012`）第 35、37、38、39、40、42、43、44、45、48、54、59、60、62、63、64、65、66、67、68、70、73、86 条，把税款核定、税收保全、强制执行、税款优先、合并分立承继、税务检查以及主要罚则的金额边界分开建模。本模块显式导入主干已有的 `CnLaw.Semantics.Economic.TaxCollection.Procedure`（其覆盖第 35、38、39、40、51、52 条），并保留审批与罚则的细粒度模型供本专题逐条对照；模块共 1646 行、298 条公开定理，含 59 个 `@[legal_model]`、34 个 `@[legal_source]`、9 个 `@[legal_auxiliary]` 声明、69 条全称充要刻画定理和 1 条条号核对辅助定理。金额统一以人民币分为整数单位，比例与倍数按整数不等式精确表达。本专题与既有 `PeerTaxAdministration.lean`、`TaxRecovery.lean` 选取的条文不重叠。

| 条文 | 待澄清之处 | 核心全称定理 |
|---|---|---|
| 第 35 条 | 六项法定情形之一的，税务机关有权核定应纳税额；六项都不成立时核定权不触发 | `assessment_authority_iff` |
| 第 37 条 | 未登记生产经营纳税人和临时经营纳税人先核定责令缴纳，不缴可扣押；缴纳后立即解除并归还；仍不缴且经县以上局长批准才可拍卖变卖抵缴 | `unregistered_business_assessment_duty_iff`、`unregistered_seizure_allowed_iff`、`seizure_release_after_payment_iff`、`seizure_auction_after_approval_iff` |
| 第 38 条 | 生产经营纳税人有根据被认为逃避纳税并在纳税期前被责令限期缴纳；限期内有明显转移隐匿迹象且不能提供担保、经县以上局长批准，且标的非个人及所扶养家属生活必需住房用品的，才可采取保全；已实施保全且限期内缴纳必须立即解除，期满未缴经批准才可扣缴或拍卖变卖；生活必需住房用品除外 | `pre_period_order_on_evasion_basis_iff`、`guarantee_requirement_on_hiding_signs_iff`、`preservation_authorized_iff`、`preservation_release_upon_payment_iff`、`preservation_conversion_after_deadline_iff`、`preservation_necessities_excluded_iff` |
| 第 39 条 | 限期内已缴税但未立即解除保全并造成合法利益损失的，税务机关承担赔偿责任 | `failure_to_release_preservation_compensation_iff` |
| 第 40 条 | 纳税人、扣缴义务人、纳税担保人逾期未缴解税款，责令后仍不缴且经县以上局长批准可强制执行；未缴滞纳金同时强制执行；生活必需住房用品除外 | `enforcement_authorized_iff`、`late_fee_enforced_simultaneously_iff`、`enforcement_necessities_excluded_iff` |
| 第 42 条 | 保全和强制执行必须依照法定权限和程序，不得查封扣押个人及所扶养家属维持生活必需的住房和用品 | `lawful_preservation_or_enforcement_iff` |
| 第 43 条 | 滥用职权违法采取或者不当采取保全、强制执行，使纳税人、扣缴义务人或者纳税担保人合法权益受损失的，依法赔偿 | `unlawful_measure_compensation_iff` |
| 第 44 条 | 欠税纳税人或者其法定代表人需要出境，应先结清税款、滞纳金或者提供担保；未结清又不担保的，可通知出境管理机关阻止出境 | `exit_tax_clearance_duty_iff`、`exit_block_notice_allowed_iff` |
| 第 45 条 | 税收优先于无担保债权，法律另有规定的除外；欠税发生在抵押、质押、留置之前的税收优先；欠税同时遇上罚款、没收违法所得的税收优先；欠税情况定期公告 | `tax_priority_over_unsecured_claim_iff`、`tax_priority_over_security_interests_iff`、`tax_priority_over_fine_or_confiscation_iff`、`tax_arrears_publication_duty_iff` |
| 第 48 条 | 合并、分立应报告并缴清税款；合并未缴清的由合并后纳税人继续履行；分立未缴清的分立后纳税人承担连带责任 | `merger_division_report_and_payment_duty_iff`、`merger_successor_liability_iff`、`division_joint_liability_iff` |
| 第 54 条 | 六类税务检查事项；查询生产经营纳税人、扣缴义务人存款账户须经县以上局长批准并持统一格式许可证明；调查税收违法案件查询涉嫌人员储蓄存款须经设区的市、自治州以上局长批准；查询资料不得用于税收以外用途 | `inspection_category_covered_iff`、`ordinary_bank_account_inquiry_allowed_iff`、`suspected_case_savings_inquiry_allowed_iff`、`inspection_data_use_lawful_iff` |
| 第 59 条 | 检查人员应出示税务检查证和税务检查通知书并保守秘密；未同时出示两项证件的，被检查人有权拒绝检查 | `refusal_right_on_credentials_missing_iff`、`inspection_confidentiality_breach_iff` |
| 第 60 条 | 第 1 款五项行为触发责令改正和罚款，一般不超过 2000 元，严重 2000 元至 1 万元；拒不办理登记且逾期不改正的可提请吊销营业执照；税务登记证件违法普通 2000 元至 1 万元、严重 1 万元至 5 万元 | `registration_violation_established_iff`、`registration_violation_fine_band_iff`、`registration_violation_fine_band_undetermined_iff`、`license_revocation_condition_iff`、`registration_certificate_fine_band_iff` |
| 第 62 条 | 纳税人逾期申报或者扣缴义务人逾期报送资料的触发责令改正和罚款；一般不超过 2000 元，严重 2000 元至 1 万元 | `late_filing_established_iff`、`late_filing_fine_band_iff`、`late_filing_fine_band_undetermined_iff` |
| 第 63 条 | 三类偷税手段之一且不缴少缴税款的构成偷税；追缴税款滞纳金并处 50% 至 5 倍罚款；扣缴义务人适用同一规则 | `tax_evasion_established_iff`、`tax_evasion_fine_band_iff`、`tax_evasion_fine_band_undetermined_iff`、`withholder_tax_evasion_established_iff` |
| 第 64 条 | 编造虚假计税依据处 5 万元以下罚款；不申报且不缴少缴税款的追缴税款滞纳金并处 50% 至 5 倍罚款 | `false_tax_basis_fine_iff`、`false_tax_basis_fine_undetermined_iff`、`non_filing_underpayment_liability_iff`、`non_filing_penalty_band_iff`、`non_filing_penalty_band_undetermined_iff` |
| 第 65 条 | 欠税纳税人转移隐匿财产妨碍追缴的，追缴税款滞纳金并处 50% 至 5 倍罚款 | `hinder_recovery_established_iff`、`hinder_recovery_fine_band_iff`、`hinder_recovery_fine_band_undetermined_iff` |
| 第 66 条 | 骗取出口退税款的追缴税款并处 1 倍至 5 倍罚款；税务机关可在规定期间停止办理出口退税 | `export_refund_fraud_established_iff`、`export_refund_fraud_fine_band_iff`、`export_refund_fraud_fine_band_undetermined_iff`、`export_refund_suspension_allowed_iff` |
| 第 67 条 | 暴力威胁拒不缴税构成抗税；情节轻微未构成犯罪的追缴税款滞纳金并处 1 倍至 5 倍罚款 | `tax_resistance_established_iff`、`minor_tax_resistance_fine_band_iff`、`minor_tax_resistance_fine_band_undetermined_iff` |
| 第 68 条 | 规定期限内不缴少缴，经责令限期缴纳逾期仍不缴的，除强制执行外可处 50% 至 5 倍罚款 | `overdue_after_order_liability_iff`、`overdue_after_order_fine_band_iff`、`overdue_after_order_fine_band_undetermined_iff` |
| 第 70 条 | 逃避、拒绝或者以其他方式阻挠检查的责令改正并罚款；一般不超过 1 万元，严重 1 万元至 5 万元 | `inspection_obstruction_established_iff`、`inspection_obstruction_fine_band_iff`、`inspection_obstruction_fine_band_undetermined_iff` |
| 第 73 条 | 金融机构三类妨碍行为之一并造成税款流失的，对机构处 10 万元至 50 万元罚款，对直接责任人员处 1000 元至 1 万元罚款 | `financial_institution_violation_iff`、`financial_institution_fine_band_iff`、`financial_institution_responsible_person_fine_band_iff` |
| 第 86 条 | 违反税收法律、行政法规应给予行政处罚的行为，五年内未被发现的，不再给予行政处罚 | `five_year_unpunished_bar_iff` |

**证明范围与全称刻画**：

59 个 `@[legal_model]` 均有带绑定变量的全称充要定理（统一命名为模型对应的 `*_iff`），对布尔条件、有限枚举输入和任意金额给出 `.established` 的完整充要条件；设有零值守卫的罚款带另以 `*_undetermined_iff` 给出返回 `.undetermined` 的充要条件。表中「核心全称定理」列与覆盖登记 `data/semantic_coverage/tax-collection-enforcement.json` 的 `theorem` 字段均指向这些全称定理。因此，删除任一合取前提、把析取改成恰取一项、把闭区间收窄为仅两端点或对内部金额判否、或漏掉任一门槛，都会被全称定理排除，不再只靠离散点值见证。

模型命名与极性约定：合规、权限或义务模型在合法、允许或触发义务时返回 `.established`；事实触发型模型在违法事实或法定触发事实成立时返回 `.established`，名称以 `...Established`、`...Triggered` 或 `...Violation` 标明。第 54 条查询资料用途模型采用与第 42 条一致的合规极性，命名为 `inspectionDataUseLawful`：未用于税收以外用途时返回 `.established`，用于税收以外用途时返回 `.negated`。各模型未引入单独的三值事实变量；零基数、零金额等条文无法判断的边界由 `.undetermined` 接收，事实本身是否查明仍由外部证据认定。

**规范边界与算例**：

- **金额单位与端点。** 金额统一以人民币分计：2000 元为 `200_000` 分，1 万元为 `1_000_000` 分，5 万元为 `5_000_000` 分，10 万元为 `10_000_000` 分，50 万元为 `50_000_000` 分，1000 元为 `100_000` 分。固定罚款区间均按闭区间判断，端点成立，端点外一分不成立；例如第 60 条第 1 款严重情形 2000 元（`200_000` 分）和 1 万元（`1_000_000` 分）都成立，1999.99 元之类低于 2000 元或者 1 万元多 1 分都不成立。第 60 条第 1 款一般档、第 62 条一般档、第 64 条第 1 款和第 70 条一般档未设正数下界；拟罚金额为 0 分（`fine = 0`）时，因罚款须为正数且条文未设下界，模型返回 `.undetermined` 而不判为落入幅度。
- **比例与倍数。** 第 63、64、65、68 条的“百分之五十以上五倍以下”以 `0 < base ∧ base ≤ 2 * fine ∧ fine ≤ 5 * base` 表示，第 66、67 条的“一倍以上五倍以下”以 `0 < base ∧ base ≤ fine ∧ fine ≤ 5 * base` 表示，均避免浮点舍入。基数须为正值：基数为 0 分时比例带无意义，模型返回 `.undetermined`，对应 `*_undetermined_iff` 全称定理；基数为正时以 10 元（`1_000` 分）为例，5 元（`500` 分）落在下限、50 元（`5_000` 分）落在上限，4.99 元和 50.01 元均不成立。
- **审批层级与例外。** 第 37、38、40 条明确写县以上税务局（分局）局长批准；第 54 条普通存款账户查询要求县以上局长批准并持全国统一格式许可证明，调查税收违法案件查询涉嫌人员储蓄存款则要求设区的市、自治州以上局长批准。第 38、40、42 条分别把个人及其所扶养家属维持生活必需的住房和用品排除在保全、强制执行和查封扣押之外，模型以显式前置条件表达这一例外。
- **未展开事项。** 主观故意、情节严重程度、实际损失和因果关系、税款与滞纳金的具体计算、拍卖变卖程序、行政复议与诉讼、刑事责任追究程序等均留作外部事实，不在本模块固化；本专题覆盖 23 条，不代替整部《税收征收管理法》的全部规范。模块另以 `all_source_article_positions_match` 核对 34 个法源锚点的条号位置。
