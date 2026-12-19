## 公募基金投资范围、股票发行申购上限、基金类别与罚则衔接

[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundLimitsSupplement.lean)补充《证券投资基金法》（2015 年修正）第 72 条、第 130 条与《公开募集证券投资基金运作管理办法》第 30、31、32 条第 1 款第（三）项、第 54、56 条的规则。比例限制、持有其他基金、杠杆和流动性下限已由 [InvestmentLimits 模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/InvestmentLimits.lean)覆盖，建仓期与被动超限调整由 [AdjustmentPeriods 模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/AdjustmentPeriods.lean)覆盖。[登记分片](../../../data/semantic_coverage/fund-limits-supplement.json)登记相应条文。

| 来源 | 规则 | Lean 证明 |
|---|---|---|
| 基金法第 72 条 | 基金财产用于上市交易的股票、债券或证监会规定的其他证券及其衍生品种；列举外未上市其他标的不在范围。 | `art72_excludes_unlisted`、`art72_covers_listed` |
| 办法第 32 条第 1 款第（三）项 | 股票发行申购的申报金额不超过基金总资产，申报数量不超过本次发行总量；总资产口径而非净值口径。 | `subscription_cap_uses_total_assets`、`subscription_nav_implies_total` |
| 办法第 30 条 | 基金资产 80% 以上投资于股票、债券、其他基金份额的分别为股票基金、债券基金、基金中基金；三项均不符合的为混合基金；同一资产口径下股票基金与债券基金、基金中基金互斥。 | `stock_bond_exclusive`、`stock_fof_exclusive`、`mixed_fund_witness` |
| 办法第 31 条 | 名称显示投资方向的，非现金基金资产的 80% 以上属于该方向；分母不是总资产。 | `direction_floor_ignores_cash`、`direction_one_fen_short` |
| 办法第 54、56 条与基金法第 130 条 | 违反第 32 条情节严重或违反第 33 条关联交易走基金法第 130 条；流动性走办法第 56 条第（八）项；建仓与调整义务走第（九）项；第 32 条未达情节严重无点名通道。 | `art32_severity_split`、`art32_ordinary_breach_has_no_named_route`、`adjustment_route_not_art32_route`、`liquidity_route_is_administrative_measure`、`art73_item6_route_is_fund_law_130`、`only_minor_art32_is_unaddressed` |

金额统一按人民币分计；比例使用交叉相乘的整数比较，「超过」不含本数，「百分之八十以上」含本数。