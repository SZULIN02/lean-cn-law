# Investor Suitability: classification by numbers, asymmetric conversion, and only three outcomes for a mismatched sale

This module formalizes the [Measures for the Administration of Investor Suitability in Securities and Futures](https://www.csrc.gov.cn/csrc/c106256/c1653849/content.shtml) (CSRC Order No. 130, promulgated 12 December 2016, effective 1 July 2017; amended by Orders No. 177 and No. 202; 43 articles). The Measures are a departmental rule, so the national-corpus article numbering does not apply and this module carries no per-article in-force check; version questions are recorded in the note instead.

The model covers five things: how the two investor classes are divided, how conversion works, why the association catalogue is a floor for risk grading, the three outcomes of a mismatched sale, and which obligation articles the penalty provisions reach. Questionnaires (Art. 16), disclosure and recording (Arts. 23–25), and internal control and self-inspection (Arts. 29–32) are outside the model.

## 1. The two classes are complementary, but the numeric tests are not symmetric

Article 7 splits investors into ordinary and professional; Article 10 adds that any investor who is not a professional investor is an ordinary one. So this is one cut, not two lists: `professional_or_ordinary` shows every investor falls on one side, `not_both` shows no investor falls on both. Article 8 provides five gates, the first three by status and the last two by numbers.

**Status gates (Art. 8(1)–(3)).** Licensed financial institutions and registered managers, the products they issue, and pension, charitable and qualified foreign funds are professional investors regardless of any number: `status_ignores_numbers` gives an entity with zero assets and `status_only_not_numeric` shows it satisfies no numeric test at all.

**Numeric gates (Art. 8(4)–(5)).**

| Gate | Test | Theorem |
| --- | --- | --- |
| Art. 8(4) | entity: net assets ≥ 20m ∧ financial assets ≥ 10m ∧ ≥ 2 years' investment experience | `entity_at_floor` |
| Art. 8(5) | individual: (financial assets ≥ 5m ∨ 3-year average income ≥ 500k) ∧ one of three experience routes | `individual_assets_path`, `individual_income_path` |

"Not less than" includes the boundary. One yuan short fails: `entity_net_assets_one_yuan_short`, `entity_fin_assets_one_yuan_short`.

## 2. Wrong measure, however large the number

| Subject | Net assets | Financial assets | 3-yr avg income | Experience | Result | Theorem |
| --- | --- | --- | --- | --- | --- | --- |
| Individual | 50m | 4,999,999 | 499,999 | 2 yrs | not professional | `individual_net_worth_irrelevant_witness` |
| Entity | 19,999,999 | 50m | 100m | 2 yrs | not professional | `entity_fin_assets_irrelevant_witness` |
| Individual | — | — | — | 30 yrs + CPA | not professional | `individual_experience_not_enough_alone` |

Net assets never enters the individual test (`individual_net_assets_irrelevant`); income never enters the entity test (`entity_income_irrelevant`). Work experience in finance does not replace investment experience for an entity (`entity_finance_work_irrelevant`), and the senior-officer / CPA / lawyer route exists only in the individual gate (`entity_senior_irrelevant`). For an individual that route does replace experience (`individual_senior_substitutes_experience`) but not the financial test (`individual_senior_needs_financial`).

## 3. Conversion runs one way easily and the other way only with consent

Article 11(2): a professional investor qualifying under Art. 8(4) or (5) may choose to become ordinary "by written notice", and the institution "shall" apply the corresponding obligations. There is no consent right; `downgraded` takes only the notice.

Article 11(3) and Article 12: an ordinary investor applying to become professional must meet lower thresholds, apply in writing and accept the risk, and "the institution has the right to decide whether to agree". Application conditions are therefore not the outcome: `conversion_needs_application_and_approval`, `no_approval_no_conversion`.

`conversion_asymmetric` puts both directions on the same entity that just meets Art. 8(4): notice alone downgrades it; an application without approval does not upgrade it; approval does.

The thresholds also run one way. Art. 8(4) (20m / 10m / 2 yrs) is stricter than Art. 11(3)(1) (10m / 5m / 1 yr), so existing professional status always suffices to apply (`entity_professional_implies_application`); the converse fails, as `convEntityWitness` (10m, 5m, 1 yr) can apply but is not a professional investor (`application_not_professional`).

Two narrow readings worth recording:

- Article 11(2) names only items (4) and (5). The three status-based classes cannot choose to become ordinary through it (`institutional_cannot_choose_ordinary`), and they are not ordinary investors either, so the upgrade route in Art. 11(3) is equally closed (`professional_cannot_apply_upgrade`).
- Article 11(3)(2) requires one year of investment or finance-related work experience and does **not** repeat the senior-officer / CPA / lawyer route from Art. 8(5). A CPA who is a professional investor by status therefore fails the experience requirement for applying back (`senior_professional_cannot_apply`). This is the literal text, not a modelling choice, and is flagged for legal review.

## 4. The catalogue level is a floor

Article 36(2), last sentence: an institution's assessed risk level "shall not be lower" than the level in the industry catalogue. The model takes `catalogueFloor assessed catalog = max assessed catalog` (`catalogue_floor_binds`).

`catalogue_floor_flips_verdict` shows why the sentence has teeth. For an investor with capacity level 2 and a product the institution grades 2, the sale is directly allowed; once the catalogue floor of 3 applies, the same product exceeds capacity and Article 19's written warning procedure becomes mandatory. Grading one notch low turns "warn first" into "sell now".

## 5. Only three outcomes for a mismatched sale

Article 18 requires a two-way judgement, Article 19 provides the procedure when the investor insists, and Article 22 lists six prohibitions. Together they yield three outcomes: allowed, allowed after a special written warning, forbidden (`verdict`).

The order follows the articles, not the amounts:

1. Art. 22(1): failing the admission requirements forbids the sale. `admission_blocks` shows there is no exception, and `admission_short_witness` walks through warning plus insistence and still forbids.
2. Within capacity: allowed, unless the sale is an active recommendation to an ordinary investor of a product outside their investment objective (Art. 22(4), `objective_mismatch_forbidden`).
3. Above capacity, four branches:
   - active recommendation to an ordinary investor: forbidden (Art. 22(3));
   - the investor is in the lowest capacity category: forbidden (Art. 22(5)), independent of channel (`lowest_blocks`), and not rescued by warning plus insistence (`lowest_never_saved`);
   - investor-initiated, special written warning given, investor still insists: allowed (Art. 19); dropping either step fails (`request_without_warning`, `request_without_insistence`);
   - active recommendation to a professional investor: Art. 22(3) covers ordinary investors only, so no prohibition in the text (`professional_recommend_not_forbidden`).

The practically important one is `recommend_forbidden_request_saved`: the same ordinary investor, the same level-3 product and the same facts are forbidden when the institution recommends and allowed after warning when the investor asks. The difference is who spoke first.

Article 19 has two preconditions the model consumes: the institution has already told the investor the product does not suit them, and it has confirmed the investor is not in the lowest capacity category. Which investors fall in that category is set by the industry association's catalogue (Art. 36(2)), not computed here.

## 6. Which obligation articles the penalties reach

Articles 39 to 41 assign violations to three bases. Article 22 is split: items (1)–(2) go to Article 40 and items (3)–(6) to Article 39, with no overlap (`art22_items_split`).

Article 41(10) is the residual: its list is Articles 6, 18–24, 26, 27 and 33, which `residual_covers_union` shows is exactly the union of the articles named by Articles 39 and 40 plus Article 22 itself.

Among Articles 6 to 33, `articles_without_penalty` computes the six that no penalty basis names: 7, 8, 9, 14, 28 and 31. Four are definitions or delegations and Article 31 merely "encourages" disclosure. **Article 28 is the odd one**: it makes the delegating and delegated sellers liable "in accordance with law" for suitability breaches in consignment sales, yet it appears neither in Articles 39–40 nor in the Article 41 residual list. On the text, consignment breaches have no administrative penalty bracket and fall back on contract and civil liability. Whether that is deliberate is a question for legal review; the model only displays the structure and draws no conclusion.

## 7. What the model does not cover

- Substantive assessment of risk recognition and risk tolerance (Arts. 10, 16, 18), which is professional judgement rather than a numeric threshold.
- The grading factors of Articles 15–17 (nine factors plus seven prudential factors): no decidable score, so the model takes the resulting level only.
- The heightened duties for ordinary investors in Article 20, the disclosure and recording rules in Articles 23–25, consignment in Articles 26–28, internal control, self-inspection, disclosure and 20-year retention in Articles 29–32, the reversed burden of proof in Article 34, and supervisory measures in Articles 35–38.
- The penalty amounts of Articles 37–42 (Article 41 is a warning plus a fine of up to 30,000 yuan); only the coverage relation is modelled.
- **Version note.** The text used is the 2020 amendment as published in the CSRC rule library. Order No. 202 (12 August 2022) amended Articles 1, 2(2), 38–40 and 41(10); the articles modelled here (7–13, 15–22, 36, 39–41) are not in that list, but that judgement should be confirmed against the republished 2022 text by the maintainers.

## 8. Reproducing the results

```
lake build CnLaw.Semantics.CivilCommercial.SecuritiesFunds.InvestorSuitability
lake env lean CnLaw/Semantics/CivilCommercial/SecuritiesFunds/InvestorSuitability.lean
```

Fifty theorems (two are `rfl` bridging lemmas) compile with no `sorry`, no `native_decide` and no custom axioms; `#print axioms` reaches at most `propext` and `Quot.sound`. Three numbers can be checked by hand: 20m net assets with 10m financial assets and two years; 5m financial assets or 500k average income; and the 3m / 300k conversion thresholds.