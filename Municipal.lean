/-! Глава 8. Субъект, территория, полномочие и действия относятся к одному
рассматриваемому делу. Предикаты обозначают гарантии и компетенции. -/
namespace Constitution.Municipal
namespace A130
inductive Matter | decideLocalMattersIndependently | possessProperty | useProperty | disposeOfProperty
def p1 (selfGovernmentSecuresForPopulation : Matter → Prop) := ∀ m, selfGovernmentSecuresForPopulation m
inductive Route | referendum | elections | otherDirectExpression | electedBodies | otherMunicipalBodies
def p2 (citizensExerciseSelfGovernmentThrough : Route → Prop) := ∀ r, citizensExerciseSelfGovernmentThrough r
theorem otherDirectForms {g} (h : p2 g) : g .otherDirectExpression := h _
end A130
namespace A131
def p1 (exercisedInMunicipalities municipalTypesSetByFederalLaw
    territoryConsidersHistoricalAndOtherLocalTraditions populationIndependentlyDeterminesStructure
    structureConformsToFederalStatutoryGeneralPrinciples : Prop) :=
  exercisedInMunicipalities ∧ municipalTypesSetByFederalLaw ∧
  territoryConsidersHistoricalAndOtherLocalTraditions ∧ populationIndependentlyDeterminesStructure ∧
  structureConformsToFederalStatutoryGeneralPrinciples
inductive Participation | formationOfBodies | appointmentOfOfficials | dismissalOfOfficials
def p1_1 (caseUnderFederalLaw procedureUnderFederalLaw : Participation → Prop)
    (stateMayParticipate : Participation → Prop) :=
  ∀ a, stateMayParticipate a ↔ caseUnderFederalLaw a ∧ procedureUnderFederalLaw a
def p2 (boundaryChangePermitted considersAffectedResidentsOpinion procedureUnderFederalLaw : Prop) :=
  boundaryChangePermitted → considersAffectedResidentsOpinion ∧ procedureUnderFederalLaw
inductive Territory | federalCity | regionalCapital | otherTerritory
def p3 (federalLawMaySetFeaturesOfPublicPower : Territory → Prop) := ∀ t, federalLawMaySetFeaturesOfPublicPower t
theorem opinionRequired : ¬ p2 True False True := fun h => (h trivial).1
end A131
namespace A132
inductive Task | manageMunicipalAssets | formulateBudget | approveBudget | executeBudget
  | introduceLocalTaxes | introduceLocalFees | resolveOtherLocalMatters
def p1 (independentMunicipalCompetence : Task → Prop)
    (mustEnsureAccessToMedicalCareWithinCompetenceAccordingToFederalLaw : Prop) :=
  (∀ t, independentMunicipalCompetence t) ∧ mustEnsureAccessToMedicalCareWithinCompetenceAccordingToFederalLaw
/-- Достаточность оценивается по потребностям конкретного переданного полномочия.
Например, передача одной денежной единицы при потребности в ста означает insufficient. -/
inductive ResourceTransfer | absent | insufficient | sufficient deriving DecidableEq
structure Delegation where
  federalLaw : Bool
  regionalLaw : Bool
  material : ResourceTransfer
  financial : ResourceTransfer
def necessaryResourcesAndBasis (d : Delegation) :=
  (d.federalLaw || d.regionalLaw) && (d.material == .sufficient && d.financial == .sufficient)
def p2 (d : Delegation) (mayConferParticularStatePower exercisingTransferredPower
    subjectToStateControl : Prop) :=
  (mayConferParticularStatePower → necessaryResourcesAndBasis d = true) ∧
  (exercisingTransferredPower → subjectToStateControl)
def p3 (municipalBodiesInUnifiedPublicPower stateBodiesInUnifiedPublicPower
    cooperateForMostEffectiveSolutionInInterestsOfTerritoryResidents : Prop) :=
  municipalBodiesInUnifiedPublicPower ∧ stateBodiesInUnifiedPublicPower ∧
  cooperateForMostEffectiveSolutionInInterestsOfTerritoryResidents
theorem transferNeedsBothResources :
    necessaryResourcesAndBasis ⟨false,true,.sufficient,.sufficient⟩ = true ∧
    necessaryResourcesAndBasis ⟨false,true,.sufficient,.absent⟩ = false ∧
    necessaryResourcesAndBasis ⟨false,true,.absent,.sufficient⟩ = false := by decide
theorem partialResourcesInsufficient :
    necessaryResourcesAndBasis ⟨false,true,.sufficient,.insufficient⟩ = false ∧
    necessaryResourcesAndBasis ⟨false,true,.insufficient,.sufficient⟩ = false := by decide
theorem exerciseRequiresControl :
    ¬ p2 ⟨false,true,.sufficient,.sufficient⟩ True True False :=
  fun h => h.2 trivial
theorem controlledExercisePossible :
    p2 ⟨false,true,.sufficient,.sufficient⟩ True True True :=
  ⟨fun _ => rfl, fun _ => trivial⟩
end A132
namespace A133
def article (judicialProtection additionalExpenseFromJointPublicFunctions
    compensationRight restrictionOfRightsEstablishedByConstitutionOrFederalLawForbidden : Prop) :=
  judicialProtection ∧ (additionalExpenseFromJointPublicFunctions → compensationRight) ∧
  restrictionOfRightsEstablishedByConstitutionOrFederalLawForbidden
theorem qualifyingExpenseCovered {g c r} (h : article g True c r) : c := h.2.1 trivial
end A133
end Constitution.Municipal
