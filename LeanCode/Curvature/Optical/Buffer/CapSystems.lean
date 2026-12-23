import Curvature.Optical.Buffer.CapEstimates

/-!
# The cap estimates for cap systems

The last assertions of Definitions `st:fd115-2:fixed-estimates` and `st:fd115-2:ray-estimates`. For
a cap system of Definition `st:aggregation:caps` with the same scale and aperture, a centre of the
system and an annular datum `h`, the weighted datum `η_ν h` is a supported input of norm at most
`γ_ν(h)`, and its integrals are the ones of the record. Hence the estimates hold with `A^ν_F h` and
`γ_ν(h)` in place of `A_F h` and `‖h‖₂`. The numbers `c₀,r_*,d₀,K₀` of the system are arbitrary.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer.AngularCap

open Aggregation (CapConstants CapSystem)
open Aggregation.Spectral (annulus Datum)
open Angular (Space Sphere)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {F : CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} {D : AngularCap P F S h η I₀ cs j} {C B₀ C₁ Kr N N' : ℝ}
    {κ : CapConstants} {ν : Sphere} {f : Space → ℂ}

/-- The integrals of a cap system at a centre are the integrals of the record for a supported input
of norm at most `γ_ν(h)`. -/
theorem system_class (D : AngularCap P F S h η I₀ cs j) (hκ : κ.c = cs) (K : CapSystem κ j)
    (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) f) : ∃ k : (D.spectral ν).data,
      ‖k‖ ≤ K.γ f ν ∧ D.Agree (D.family ν k) (D.systemFamily K ν f) := by
  subst hκ
  obtain ⟨k,hk,hn⟩ := K.exists_class hν d
  refine ⟨k,hn,fun V _ _ _ a ha p hp => ?_⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ha p hp).continuousOn
  exact K.op_spectral D.phase hν d hk hp (ha p hp).stronglyMeasurable fun θ _ => hC θ (mem_univ θ)

theorem squareWeight_continuous {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (ν : Sphere)
    {U : ℝ × Space → Sphere → ℝ} (hU : Continuous (U p)) :
    Continuous (D.squareWeight ν U p) := by
  have hw := (D.w_smooth hp ν).continuous
  exact ((Real.continuous_sqrt.comp
    (((D.slab.slice p).continuous.comp hw).clm_apply hw)).pow 2).mul hU

theorem SquareBounds.transfer {T T' : CapFamily} (H : D.SquareBounds C B₀ ν T N)
    (hT : D.Agree T T') (h0 : 0 ≤ C) (hB : 0 ≤ B₀) (hN : 0 ≤ N) (hN' : N ≤ N') :
    D.SquareBounds C B₀ ν T' N' := by
  have h1 : 0 ≤ 3*√3*(B₀*cs)^2 * C := by positivity
  exact ⟨H.one.transfer hT (fun _ hp => squareWeight_continuous hp ν continuous_const) h1 hB
      zero_le_one hN le_rfl hN',
    H.lapse.transfer hT (fun _ hp => squareWeight_continuous hp ν
      (D.symbols_continuous hp 0 0).2.2) h1 hB zero_le_one hN le_rfl hN',
    fun a ha q => (H.weight a ha q).transfer hT (fun _ hp => squareWeight_continuous hp ν
      (D.symbols_continuous hp a q).2.1) h1 hB (D.weight_pos q).le hN le_rfl hN'⟩

/-- The fixed-time and bulk estimates for every cap system with the same `j,c_*`, every centre and
every annular datum, including the ones with an additional factor `|w|²`. -/
theorem FixedEstimates.caps (H : D.FixedEstimates C B₀) (hκ : κ.c = cs) (K : CapSystem κ j)
    (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) f) :
    D.FixedBounds C B₀ ν (D.systemFamily K ν f) (K.γ f ν) ∧
      D.SquareBounds C B₀ ν (D.systemFamily K ν f) (K.γ f ν) := by
  obtain ⟨k,hn,hk⟩ := D.system_class hκ K hν d
  have hB := zero_le_one.trans H.one_le_B₀
  exact ⟨(H.bounds ν k).transfer hk H.C_pos.le hB (norm_nonneg _) le_rfl hn,
    (H.square ν k).transfer hk H.C_pos.le hB (norm_nonneg _) hn⟩

/-- The centre-ray estimates for every cap system with the same `j,c_*`, every centre and every
annular datum. -/
theorem RayEstimates.caps (H : D.RayEstimates C C₁ Kr) (hκ : κ.c = cs) (K : CapSystem κ j)
    (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) f) :
    D.RayBounds C C₁ Kr ν (D.systemFamily K ν f) (K.γ f ν) := by
  obtain ⟨k,hn,hk⟩ := D.system_class hκ K hν d
  exact (H.bounds ν k).transfer hk H.C_pos.le (zero_le_one.trans H.one_le_C₁) (norm_nonneg _)
    le_rfl hn

end Curvature.Optical.Buffer.AngularCap
