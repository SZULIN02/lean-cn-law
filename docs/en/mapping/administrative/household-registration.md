---

## Regulations of the PRC on Household Registration (Articles 1–24)

The Regulations of the People's Republic of China on Household Registration (`cn_04_001`) were adopted by the 91st Meeting of the Standing Committee of the First National People's Congress on 9 January 1958 and promulgated into force on the same day (`1958-01-09`). This topic formalizes all 24 articles with three-valued factual evaluation rules, universal boundary theorems, and verbatim norm projections.

The legacy Article 18 name-change model in `CnLaw/Semantics/Administrative/PublicServices/Identity.lean` and its coverage entry remain untouched. Three cohesive modules are added in the same canonical directory to cover the full 24-article statute, including three-valued modeling and norm projections for Article 18.

### 1. General Principles, Jurisdiction, Registers, and Household Units (Articles 1–6)

Module `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations`, namespace `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations`

| Article | Models and Theorems | Statutory Requirements, Boundaries, and Scope |
| --- | --- | --- |
| Art. 1 | `art1PurposesModel`, `art1_purposes_complete` | Enumerates the three legislative purposes: maintaining social order, protecting citizens' rights and interests, and serving socialist construction. |
| Art. 2 | `registrationRegime`, `art2_regime_established`, `art2_regime_negated`, `art2_mutually_exclusive` | Civilian PRC citizens register under these Regulations; active-duty servicemembers are handled by military organs under dedicated rules; resident foreigners and stateless persons fall under these Regulations unless other decrees provide otherwise. The two regimes are mutually exclusive. |
| Art. 3 | `localityJurisdictionAndOrgan`, `art3_jurisdiction_partition`, `registrationHandlingMode`, `art3_handling_mode_iff` | Cities and towns with public security stations use the station's jurisdiction and organ; townships and towns without stations use township/town jurisdiction and people's committees. Distinguishes unit-specialist assistance, cooperative-specialist assistance, and direct registration by the organ. |
| Art. 4 | `bookletIssuanceRule`, `art4_booklet_issuance_iff`, `identityProofEffect`, `art4_proof_effect_iff` | Cities, waterborne areas, and towns with public security stations issue one household booklet per household; rural areas issue per cooperative and not outside cooperatives. Entries in either the household register or household booklet carry evidentiary effect proving citizen identity. |
| Art. 5 | `householdFormationRule`, `art5_household_formation_iff` | Living with a person in charge forms one household headed by that person; living alone forms a single-person household headed by oneself; unit premises and public dormitories form collective or separate households. Upstream structured norm extraction covers only the final sentence on the household head's reporting duty; the first four sentences retain verbatim lexical mappings without synthetic projections. |
| Art. 6 | `permanentResidenceCheck`, `art6_permanent_established`, `art6_permanent_negated`, `art6_boundary_witnesses` | Citizens must register as permanent residents at their habitual residence; holding more than one permanent registration (`2` or more) breaches the single-place rule, while `0` or `1` does not constitute duplicate registration and missing count stays undetermined. |

### 2. Birth, Death, and Migration Registration (Articles 7–14)

Module `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration`, namespace `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration`

| Article | Models and Theorems | Statutory Requirements, Boundaries, and Scope |
| --- | --- | --- |
| Art. 7 | `birthRegistrationCheck`, `art7_declarant_established`, `art7_declarant_negated`, `art7_timely_ordinary`, `art7_month_boundary_examples` | Ordinary newborn births are declared by the household head, relative, caretaker, or neighbor within one calendar month (`addMonthsClamped? 1`, e.g., `1958-01-31` to `1958-02-28`); foundlings are declared by the adopter or foundling institution without importing the one-month ceiling. |
| Art. 8 | `deathRegistrationRules`, `art8_urban_and_temp_rules`, `art8_immediate_report_iff`, `art8_rural_month_boundary` | Urban deaths are declared before burial and rural deaths within one calendar month; death at a temporary residence triggers inter-organ notification to cancel permanent registration; accidental death or death of unknown cause obligates the household head or discoverer to report immediately. |
| Art. 9 | `newbornDualRegistrationDuty`, `art9_dual_duty_iff` | A live-born infant who dies before birth registration is declared triggers simultaneous birth and death registration; prior birth registration negates this dual-reporting duty. |
| Art. 10 | `moveOutCheck`, `art10_gates_iff` | General move-out is declared by the citizen or household head prior to departure; rural-to-urban moves require one of three certificates (labor employment, school admission, or urban move-in permit); moves to border regions require approval from the home county, city, or municipal district public security organ. |
| Art. 11 | `conscriptionMoveOutCheck`, `art11_conscription_iff` | Conscripted citizens declare move-out deregistration before enlistment with the enlistment notice, and no migration certificate is issued. |
| Art. 12 | `arrestDeregistrationDuty`, `art12_arrest_notice_iff` | When notifying the family of an arrested offender, the arresting organ simultaneously notifies the habitual-residence household registration organ to cancel registration. |
| Art. 13 | `moveInWithinDeadline`, `art13_deadline_iff`, `noCertCredentialMatches`, `art13_nocert_match_iff`, `art13_boundary_witnesses` | Move-in registration must be declared within 3 days in urban areas and 10 days in rural areas from arrival (reversed dates fail closed as undetermined); citizens without migration certificates must present the exact substitute credential matching their category (discharged servicemembers, returning overseas Chinese or students, or released persons). |
| Art. 14 | `supervisedMigrationCheck`, `art14_supervised_iff` | Parolees, probationers, persons under surveillance, and persons deprived of political rights require forwarding by the registration organ and approval by the county/city/district court or public security organ before moving out, and must declare move-in immediately upon arrival. |

### 3. Temporary Stay, Amendments, Liability, and Supplementary Provisions (Articles 15–24)

Module `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationStayAndChanges`, namespace `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationStayAndChanges`

| Article | Models and Theorems | Statutory Requirements, Boundaries, and Scope |
| --- | --- | --- |
| Art. 15 | `tempStayRules`, `art15_temp_stay_iff`, `art15_boundary_witnesses` | Non-hotel stays of 3 days or more (`2` negative, `3` positive) in a city outside the home city/county require temporary stay registration and departure deregistration; hotel stays always require immediate guestbook registration by the hotel; non-hotel stays within the home city/county or in outside rural areas are exempt. |
| Art. 16 | `exceedsThreeCalendarMonths`, `extendedPrivateStayDuties`, `art16_three_month_threshold`, `art16_return_duty_iff`, `art16_calendar_boundary_witnesses` | Private absences strictly exceeding three calendar months (`1958-01-31` to `1958-04-30` does not exceed; `1958-05-01` exceeds) require applying for an extension or completing migration; lacking both extension grounds and migration conditions triggers a duty to return to habitual residence. |
| Art. 17 | `changeOrCorrectionRules`, `art17_rules_iff` | Independently evaluates the household head's or citizen's declaration duty, the organ's duty to amend or correct only after verifying the facts, and the organ's discretionary authority to request supporting proof when deemed necessary. |
| Art. 18 | `nameChangeEligible`, `art18_name_change_iff`, `art18_age_boundary` | Under age 18, the person, parents, or adopter may apply for a name change; at age 18 and above, only the person may apply (exact boundary between 17 and 18). |
| Art. 19 | `householdChangeDeclarationDuty`, `art19_change_duty_iff` | Marriage, divorce, adoption, acknowledgment, household split, household merger, disappearance, recovery, or other causes actually resulting in household change trigger a change-registration declaration duty by the household head or citizen. |
| Art. 20 | `violationLiabilityRules`, `art20_liability_iff`, `art20_hotel_manager_boundary` | Covers all five enumerated violation categories (including the five document-abuse acts in Item 3 and the hotel-manager requirement in Item 5), routing established violations to public security penalties or criminal liability by severity. |
| Art. 21 | `judicialReferralDuty`, `art21_referral_iff` | Discovery of statutory criminal offenders during household registration work obligates the registration organ to refer the matter to judicial organs for criminal prosecution (faithfully preserving 1958 statutory terminology). |
| Art. 22 | `documentFormAuthority`, `costFeePaymentDuty`, `art22_authority_and_fee_iff` | The Ministry of Public Security prescribes uniform formats for booklets, registers, forms, and certificates, while provincial-level public security organs coordinate printing; citizens pay cost fees when receiving household booklets and migration certificates. |
| Art. 23 | `separateMeasuresAuthority`, `art23_separate_measures_iff` | Autonomous organs of ethnic autonomous areas may formulate separate measures in line with the spirit of these Regulations and local conditions. |
| Art. 24 | `regulationInForceOn`, `art24_commencement_boundary` | These Regulations entered into force upon promulgation on 9 January 1958 (`1958-01-08` negated, `1958-01-09` established, invalid calendar dates negated, missing date undetermined). |
