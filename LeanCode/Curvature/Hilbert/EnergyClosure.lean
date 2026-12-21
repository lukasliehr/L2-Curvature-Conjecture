import Curvature.Hilbert.EnergyClosure.Space

/-!
# Real Hilbert structure and density of tests in energy

For `st:hilbert-a:identification`, first show that the differential
maps onto the closure of the test differentials. Sobolev's inequality
turns Cauchy sequences there into Cauchy sequences in scalar L⁶,
also when the embedding constant is zero. The energy inner product
is the one induced by this bijection.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {T : Submodule ℝ (X → ℝ)} {S : ℝ}

section Range

variable [NormedSpace ℝ E] {D : T →ₗ[ℝ] (X → E)}

theorem EnergyData.mem_closedRange (h : EnergyData μ T D S) (b : Lp E 2 μ) :
    b ∈ h.closedRange ↔ ∃ a : Lp ℝ 6 μ, (a,b) ∈ h.closedGraph := by
  change b ∈ closure (Set.range h.differentials) ↔ _
  constructor
  · intro hb
    obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hb
    choose t he using hf
    rw [← funext he] at ht
    have hc : CauchySeq (fun n => h.values (t n)) := by
      have hh := (cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq).const_mul S
      rw [mul_zero] at hh
      apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun _ => dist_nonneg) (fun ij => ?_)
      simpa only [dist_eq_norm,map_sub] using h.estimate (t ij.1 - t ij.2)
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨a,mem_closure_of_tendsto (ha.prodMk_nhds ht)
      (.of_forall fun n => ⟨t n,rfl⟩)⟩
  · rintro ⟨a,hab⟩
    obtain ⟨t,_,ht⟩ := (h.mem_graph.mp hab).approx
    have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => D (t n)) (fun n => h.tests.differential (t n)) b (Lp.memLp b)).mpr ht
    rw [Lp.toLp_coeFn] at hlim
    exact mem_closure_of_tendsto hlim (.of_forall fun n => ⟨t n,rfl⟩)

namespace EnergySpace
variable {h : EnergyData μ T D S}

theorem mem_range (u : EnergySpace h) : u.differential ∈ h.closedRange :=
  (h.mem_closedRange _).mpr ⟨u.value,h.mem_graph.mpr u.graph⟩

theorem range_iff (h : EnergyData μ T D S) (b : Lp E 2 μ) :
    b ∈ h.closedRange ↔ ∃ u : EnergySpace h, u.differential = b := by
  constructor
  · intro hb
    obtain ⟨a,ha⟩ := (h.mem_closedRange b).mp hb
    obtain ⟨u,_,hu⟩ := (graph_iff h).mp (h.mem_graph.mp ha)
    exact ⟨u,Lp.ext hu⟩
  · rintro ⟨u,rfl⟩
    exact u.mem_range

end EnergySpace
end Range

namespace EnergySpace

variable [InnerProductSpace ℝ E] {D : T →ₗ[ℝ] (X → E)} {h : EnergyData μ T D S}

instance : NormedAddCommGroup (EnergySpace h) :=
  NormedAddCommGroup.induced _ _ (differentialₗ h) differential_injective

instance : InnerProductSpace ℝ (EnergySpace h) :=
  InnerProductSpace.induced (differentialₗ h)

-- Use the same normed-space instance under iterated continuous duals.
instance : NormedSpace ℝ (EnergySpace h) :=
  (inferInstance : InnerProductSpace ℝ (EnergySpace h)).toNormedSpace

theorem norm_differential (u : EnergySpace h) : ‖u.differential‖ = ‖u‖ := rfl

theorem sobolev (u : EnergySpace h) : ‖u.value‖ ≤ S * ‖u‖ := u.value_bound

/-- The same type of actual classes now carries the energy norm. -/
def differentialL (h : EnergyData μ T D S) : EnergySpace h →ₗᵢ[ℝ] Lp E 2 μ :=
  ⟨differentialₗ h,fun _ => rfl⟩

theorem differentialL_apply (h : EnergyData μ T D S) (u : EnergySpace h) :
    differentialL h u = u.differential := rfl

def valueL (h : EnergyData μ T D S) : EnergySpace h →L[ℝ] Lp ℝ 6 μ :=
  (valueₗ h).mkContinuous S fun u => u.sobolev

theorem valueL_apply (h : EnergyData μ T D S) (u : EnergySpace h) : valueL h u = u.value := rfl

theorem norm_valueL_le (h : EnergyData μ T D S) : ‖valueL h‖ ≤ S :=
  (valueL h).opNorm_le_bound h.nonneg fun u => u.sobolev

def equivalence (h : EnergyData μ T D S) : EnergySpace h ≃ₗᵢ[ℝ] h.closedRange :=
  LinearIsometryEquiv.ofSurjective
    (⟨(differentialₗ h).codRestrict h.closedRange mem_range, fun _ => rfl⟩ :
      EnergySpace h →ₗᵢ[ℝ] h.closedRange)
    (fun b => by
      obtain ⟨u,hu⟩ := (range_iff h b.val).mp b.property
      exact ⟨u,Subtype.ext hu⟩)

theorem equivalence_apply (h : EnergyData μ T D S) (u : EnergySpace h) :
    (equivalence h u).val = u.differential := rfl

instance [CompleteSpace E] : CompleteSpace (EnergySpace h) := by
  letI : CompleteSpace h.closedRange :=
    h.differentials.range.isClosed_topologicalClosure.completeSpace_coe
  exact (equivalence h).toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem complete [CompleteSpace E] (h : EnergyData μ T D S) : CompleteSpace (EnergySpace h) :=
  inferInstance

theorem norm_representatives (u : EnergySpace h) {f : X → ℝ} {b : X → E}
    (hf : ⇑u.value =ᵐ[μ] f) (hb : ⇑u.differential =ᵐ[μ] b) :
    ‖u‖ = (eLpNorm b 2 μ).toReal ∧
      (eLpNorm f 6 μ).toReal ≤ S * (eLpNorm b 2 μ).toReal := by
  rw [← eLpNorm_congr_ae hf, ← eLpNorm_congr_ae hb, ← Lp.norm_def, ← Lp.norm_def]
  exact ⟨u.norm_differential.symm,u.value_bound⟩

theorem inner_eq (u v : EnergySpace h) :
    ⟪u,v⟫ = ∫ x, ⟪u.differential x,v.differential x⟫ ∂μ :=
  L2.inner_def u.differential v.differential

theorem inner_representatives (u v : EnergySpace h) {F G : X → E}
    (hu : F =ᵐ[μ] u.differential) (hv : G =ᵐ[μ] v.differential) :
    Integrable (fun x => ⟪F x,G x⟫) μ ∧ ⟪u,v⟫ = (∫ x, ⟪F x,G x⟫ ∂μ) ∧
    (∫ x, |⟪F x,G x⟫| ∂μ) ≤ ‖u‖ * ‖v‖ :=
  inner_pairing hu hv

/-- A common test sequence converges in energy and in L⁶. -/
theorem approximate (u : EnergySpace h) :
    ∃ t : ℕ → T, Tendsto (fun n => test h (t n)) atTop (𝓝 u) ∧
      Tendsto (fun n => h.values (t n)) atTop (𝓝 u.value) := by
  obtain ⟨t,ht,ht'⟩ := u.graph.approx
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (t n).val) (fun n => h.tests.value (t n)) _ (Lp.memLp u.value)).mpr ht
  have hd := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => D (t n)) (fun n => h.tests.differential (t n)) _ (Lp.memLp u.differential)).mpr ht'
  rw [Lp.toLp_coeFn] at hv hd
  refine ⟨t,?_,hv⟩
  have he : Tendsto (fun n => equivalence h (test h (t n))) atTop (𝓝 (equivalence h u)) := by
    apply tendsto_subtype_rng.mpr
    simp only [equivalence_apply,test_differential]
    exact hd
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using
    ((equivalence h).symm.continuous.tendsto (equivalence h u)).comp he

theorem test_dense (h : EnergyData μ T D S) : DenseRange (test h) := by
  intro u
  obtain ⟨t,ht,_⟩ := u.approximate
  exact mem_closure_of_tendsto ht (.of_forall fun n => ⟨t n,rfl⟩)

end EnergySpace
end Curvature.Hilbert
