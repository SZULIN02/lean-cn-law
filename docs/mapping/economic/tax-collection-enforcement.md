## 税款核定、保全、强制执行、税务检查与主要罚则（`CnLaw/Semantics/Economic/Taxation/CollectionEnforcement.lean`）

[形式化模型](../../../CnLaw/Semantics/Economic/Taxation/CollectionEnforcement.lean)

本专题依据《中华人民共和国税收征收管理法》（2015 年 4 月 24 日修正施行，`cn_05_012`）第 35、37、38、39、40、42、43、44、45、48、54、59、60、62、63、64、65、66、67、68、70、73、86 条，把税款核定、税收保全、强制执行、税款优先、合并分立承继、税务检查以及主要罚则的金额边界分开建模。模块共 1131 行、229 条公开定理，含 59 个 `@[legal_model]`、34 个 `@[legal_source]`、9 个 `@[legal_auxiliary]` 声明和 1 条条号核对辅助定理。金额统一以人民币分为整数单位，比例与倍数按整数不等式精确表达。本专题与既有 `PeerTaxAdministration.lean`、`TaxRecovery.lean` 选取的条文不重叠。

| 条文 | 待澄清之处 | 核心定理 |
|---|---|---|
| 第 35 条 | 六项法定情形之一的，税务机关有权核定应纳税额；六项都不成立时核定权不触发 | `assessment_ground_no_books`、`assessment_no_ground_denied` |
| 第 37 条 | 未登记生产经营纳税人和临时经营纳税人先核定责令缴纳，不缴可扣押；缴纳后立即解除并归还；仍不缴且经县以上局长批准才可拍卖变卖抵缴 | `unregistered_assessment_triggered`、`auction_allowed_with_approval`、`auction_denied_without_approval` |
| 第 38 条 | 有根据认为逃避纳税可在纳税期前责令缴纳；限期内有明显转移隐匿迹象可要求担保；不能担保且经县以上局长批准才可保全；限期内缴纳必须立即解除，期满未缴经批准才可扣缴或拍卖变卖；生活必需住房用品除外 | `preservation_authorized_when_all_conditions`、`preservation_denied_when_guarantee_provided`、`preservation_release_required`、`preservation_conversion_allowed`、`preservation_necessities_excluded` |
| 第 39 条 | 限期内已缴税但未立即解除保全并造成合法利益损失的，税务机关承担赔偿责任 | `failure_to_release_compensation_triggered`、`no_release_compensation_without_loss` |
| 第 40 条 | 纳税人、扣缴义务人、纳税担保人逾期未缴解税款，责令后仍不缴且经县以上局长批准可强制执行；未缴滞纳金同时强制执行；生活必需住房用品除外 | `enforcement_authorized_all_conditions`、`late_fee_enforced_simultaneously`、`enforcement_necessities_excluded` |
| 第 42 条 | 保全和强制执行必须依照法定权限和程序，不得查封扣押个人及所扶养家属维持生活必需的住房和用品 | `lawful_measure_when_statutory_and_non_necessary`、`unlawful_measure_when_necessary_item` |
| 第 43 条 | 滥用职权违法采取或者不当采取保全、强制执行，使纳税人、扣缴义务人或者纳税担保人合法权益受损失的，依法赔偿 | `compensation_for_abusive_measure`、`compensation_for_improper_measure`、`no_compensation_without_loss` |
| 第 44 条 | 欠税纳税人或者其法定代表人需要出境，应先结清税款、滞纳金或者提供担保；未结清又不担保的，可通知出境管理机关阻止出境 | `exit_clearance_duty_triggered`、`exit_block_allowed_when_unsettled`、`exit_block_denied_when_settled` |
| 第 45 条 | 税收优先于无担保债权，法律另有规定的除外；欠税发生在抵押、质押、留置之前的税收优先；欠税同时遇上罚款、没收违法所得的税收优先；欠税情况定期公告 | `tax_priority_over_unsecured_claim`、`tax_priority_over_prior_security_interest`、`tax_priority_over_fine_or_confiscation`、`arrears_publication_required` |
| 第 48 条 | 合并、分立应报告并缴清税款；合并未缴清的由合并后纳税人继续履行；分立未缴清的分立后纳税人承担连带责任 | `merger_successor_liability_triggered`、`division_joint_liability_triggered` |
| 第 54 条 | 六类税务检查事项；查询生产经营纳税人、扣缴义务人存款账户须经县以上局长批准并持统一格式许可证明；调查税收违法案件查询涉嫌人员储蓄存款须经设区的市、自治州以上局长批准；查询资料不得用于税收以外用途 | `inspection_bank_accounts_category`、`ordinary_bank_inquiry_allowed`、`suspect_savings_inquiry_allowed`、`non_tax_use_prohibited` |
| 第 59 条 | 检查人员应出示税务检查证和税务检查通知书并保守秘密；未同时出示两项证件的，被检查人有权拒绝检查 | `refusal_right_when_both_credentials_missing`、`no_refusal_right_when_both_shown`、`confidentiality_breach_established` |
| 第 60 条 | 第 1 款五项行为触发责令改正和罚款，一般不超过 2000 元，严重 2000 元至 1 万元；拒不办理登记且逾期不改正的可提请吊销营业执照；税务登记证件违法普通 2000 元至 1 万元、严重 1 万元至 5 万元 | `registration_violation_item1`、`registration_fine_serious_upper_edge`、`license_revocation_condition_triggered`、`certificate_fine_serious_upper_edge` |
| 第 62 条 | 纳税人逾期申报或者扣缴义务人逾期报送资料的触发责令改正和罚款；一般不超过 2000 元，严重 2000 元至 1 万元 | `late_filing_taxpayer_triggered`、`late_filing_fine_ordinary_upper`、`late_filing_fine_serious_upper` |
| 第 63 条 | 三类偷税手段之一且不缴少缴税款的构成偷税；追缴税款滞纳金并处 50% 至 5 倍罚款；扣缴义务人适用同一规则 | `evasion_books_means_with_underpayment`、`evasion_fine_lower_edge`、`evasion_fine_upper_edge`、`withholder_evasion_triggered` |
| 第 64 条 | 编造虚假计税依据处 5 万元以下罚款；不申报且不缴少缴税款的追缴税款滞纳金并处 50% 至 5 倍罚款 | `false_basis_fine_below_limit`、`non_filing_underpayment_triggered`、`non_filing_fine_upper_edge` |
| 第 65 条 | 欠税纳税人转移隐匿财产妨碍追缴的，追缴税款滞纳金并处 50% 至 5 倍罚款 | `hinder_recovery_triggered`、`hinder_fine_upper_edge` |
| 第 66 条 | 骗取出口退税款的追缴税款并处 1 倍至 5 倍罚款；税务机关可在规定期间停止办理出口退税 | `export_refund_fraud_triggered`、`export_refund_fine_upper_edge`、`export_refund_suspension_allowed` |
| 第 67 条 | 暴力威胁拒不缴税构成抗税；情节轻微未构成犯罪的追缴税款滞纳金并处 1 倍至 5 倍罚款 | `tax_resistance_triggered`、`minor_resistance_fine_upper_edge` |
| 第 68 条 | 规定期限内不缴少缴，经责令限期缴纳逾期仍不缴的，除强制执行外可处 50% 至 5 倍罚款 | `overdue_after_order_triggered`、`overdue_fine_upper_edge` |
| 第 70 条 | 逃避、拒绝或者以其他方式阻挠检查的责令改正并罚款；一般不超过 1 万元，严重 1 万元至 5 万元 | `obstruction_evasion_triggered`、`obstruction_serious_upper_edge` |
| 第 73 条 | 金融机构三类妨碍行为之一并造成税款流失的，对机构处 10 万元至 50 万元罚款，对直接责任人员处 1000 元至 1 万元罚款 | `financial_institution_refuses_inspection_with_loss`、`institutional_fine_upper_edge`、`responsible_person_fine_upper_edge` |
| 第 86 条 | 违反税收法律、行政法规应给予行政处罚的行为，五年内未被发现的，不再给予行政处罚 | `five_years_undiscovered_bar_triggered`、`five_years_but_discovered_not_barred` |

**规范边界与算例**：

- **金额单位与端点。** 金额统一以人民币分计：2000 元为 `200_000` 分，1 万元为 `1_000_000` 分，5 万元为 `5_000_000` 分，10 万元为 `10_000_000` 分，50 万元为 `50_000_000` 分，1000 元为 `100_000` 分。固定罚款区间均按闭区间判断，端点成立，端点外一分不成立；例如第 60 条第 1 款严重情形 2000 元（`200_000` 分）和 1 万元（`1_000_000` 分）都成立，1981 元之类低于 2000 元或者 1 万元多 1 分都不成立。
- **比例与倍数。** 第 63、64、65、68 条的“百分之五十以上五倍以下”用整数不等式 `base ≤ 2 * fine ∧ fine ≤ 5 * base` 表示，避免浮点舍入；以 10 元（`1_000` 分）为基数时，5 元（`500` 分）落在下限、50 元（`5_000` 分）落在上限，4.99 元和 50.01 元均不成立。第 66、67 条的“一倍以上五倍以下”用 `base ≤ fine ∧ fine ≤ 5 * base` 表示。
- **审批层级与例外。** 第 37、38、40 条明确写县以上税务局（分局）局长批准；第 54 条普通存款账户查询要求县以上局长批准并持全国统一格式许可证明，调查税收违法案件查询涉嫌人员储蓄存款则要求设区的市、自治州以上局长批准。第 38、40、42 条分别把个人及其所扶养家属维持生活必需的住房和用品排除在保全、强制执行和查封扣押之外，模型以显式前置条件表达这一例外。
- **未展开事项。** 主观故意、情节严重程度、实际损失和因果关系、税款与滞纳金的具体计算、拍卖变卖程序、行政复议与诉讼、刑事责任追究程序等均留作外部事实，不在本模块固化；本专题覆盖 23 条，不代替整部《税收征收管理法》的全部规范。模块另以 `all_source_article_positions_match` 核对 34 个法源锚点的条号位置。