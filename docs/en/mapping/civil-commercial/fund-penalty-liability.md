## Penalty routing and fine bands for prohibited fund-asset conduct

The [model](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundPenaltyLiability.lean) adds the division of work between Article 129(1) and Article 130 of the Securities Investment Fund Law (2015 amendment) for Article 73 items and paragraph 2, together with the fine bands. The underlying prohibitions and related-party procedure live in the [ProhibitedActs model](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ProhibitedActs.lean). The [registration shard](../../../data/semantic_coverage/fund-penalty-liability.json) registers Articles 129 and 130.

| Source | Rule | Lean proof |
|---|---|---|
| Art. 129(1) | Reaches Article 73(1) items (1)–(5), (7) and breaches of Article 73(2), routing them to Article 129. | `article129_covers_six_items`, `related_party_not_under_article130` |
| Art. 130 | Reaches only Article 73(1) item (6), routing it to Article 130. | `item6_only_uses_article130` |
| Art. 130 consequences | Securities Law punishment and suspension or revocation of fund practice qualification for responsible persons stand together; the manager itself is not a qualification-sanction subject under this article. | `article130_requires_both`, `article130_not_for_manager_entity` |
| Art. 129(1) fine bands | Entity: RMB 100,000–1,000,000; responsible persons: RMB 30,000–300,000; both endpoints included, one fen outside fails. | `fine_band_includes_lower_bound`, `fine_band_excludes_one_fen_above`, `person_band_ceiling_below_entity_ceiling`, `entity_floor_above_person_floor` |
| Remediation deadline | Articles 129 and 130 set fines and qualification sanctions only; neither sets a remediation deadline. | `no_remediation_deadline_in_penalty_articles` |

The entry point is `penaltyChannel : ProhibitedKind → PenaltyChannel`; paragraph 2 is recorded separately in `relatedPartyPenaltyChannel` as an Article 129 route. Amounts are in RMB fen.