import Curvature.LowReference.Forcing.Represent
import Curvature.LowReference.FramedReference.CutTests
import Curvature.LowReference.SignedDatum.Product

/-!
# The quantities on a prefix of a restricted slab

For `st:a30-framed-reference:windows`. The quantities `Φ_j(r)`, `j ∈ J_ref`, for the restriction of
a slab to `[0,s]` are those of the slab, for `0 < r ≤ s`. Births at or after s contribute zero,
because the cut of a level at one time has measure zero. The smooth potential of the restriction is
the restricted one, so its derivatives and its wave sources agree at all retained times.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.FramedReference

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open DivCurl (arrayNorm)
open Selected (referenceValue)
open Strategy (Pair Phases ReferenceLabel Sign Slab)
open Strategy.Label
open TimeWindow (box_entries_smooth contraction_restrict flux flux_eq flux_le flux_term scalar_eq
  restrict_box sourceTerm sourceTerm_eq)

local notation "A₄" => 𝓡∂ 4

universe u

variable {S : Slab.{u}} {r s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) (hr : r ≤ s)

section Norms

variable {ι : Type*} [Fintype ι] {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (hV : ∀ a, V a = U a ∘ S.inc h₀ hs)

include hV

theorem len_inc : (S.restrict h₀ hs).len V = S.len U ∘ S.inc h₀ hs :=
  funext fun p => congrArg arrayNorm (funext fun a => congrFun (hV a) p)

include hr

theorem mixed_cut (p q : ℝ≥0∞) : (S.restrict h₀ hs).mixed (Ioo 0 r) p q
    ((S.restrict h₀ hs).len V) = S.mixed (Ioo 0 r) p q (S.len U) := by
  rw [len_inc h₀ hs hV]
  exact S.restrict_mixed h₀ hs measurableSet_Ioo (fun t ht => ⟨ht.1.le,ht.2.le.trans hr⟩) p q _

theorem total_cut : (S.restrict h₀ hs).total r ((S.restrict h₀ hs).len V) =
    S.total r (S.len U) := by
  rw [len_inc h₀ hs hV]
  exact S.restrict_total h₀ hs hr _

end Norms

section Faces

variable (Q : Phases S)

include hr in
/-- The flux through the fixed faces. Births at or after s contribute zero. -/
theorem flux_cut : flux (Q.restrict h₀ hs) r = flux Q r := by
  have key (σ : Sign) (θ : Sphere) (v : ℝ) {b : ℝ} (hb : 0 ≤ b) :
      eLpNorm (fun p => arrayNorm ((S.restrict h₀ hs).RL p
        (((Q.restrict h₀ hs).signed σ θ).null.L p))) 2 ((((Q.restrict h₀ hs).signed σ θ).face
          v).restrict {p | (S.restrict h₀ hs).t p ∈ Icc b r}) =
      eLpNorm (fun p => arrayNorm (S.RL p ((Q.signed σ θ).null.L p))) 2
        (((Q.signed σ θ).face v).restrict {p | S.t p ∈ Icc b r}) := by
    rw [← face_times_norm hs (Q.signed σ θ) v h₀ measurableSet_Icc (Icc_subset_Icc hb hr)]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun p => congrArg arrayNorm
      (funext (contraction_restrict h₀ hs (Q.signed σ θ) p)))
  refine le_antisymm (flux_le.mpr fun σ θ v b hb => ?_) (flux_le.mpr fun σ θ v b hb => ?_)
  · have hb' : b ∈ Ico 0 s := hb
    rw [key σ θ v hb'.1]
    exact flux_term Q r σ θ v ⟨hb'.1,hb'.2.trans_le hs⟩
  · rcases le_or_gt s b with h | h
    · have hz : (Q.signed σ θ).face v {p | S.t p ∈ Icc b r} = 0 :=
        measure_mono_null (fun p hp => hp.2.antisymm ((hr.trans h).trans hp.1))
          ((Q.signed σ θ).face_time v r)
      rw [Measure.restrict_eq_zero.mpr hz,eLpNorm_measure_zero]
      exact zero_le
    · rw [← key σ θ v hb.1]
      exact flux_term (Q.restrict h₀ hs) r σ θ v ⟨hb.1,h⟩

/-- The full prefixes and the signed sublevels of the fixed phases up to the time r. -/
def levelRegions (Q : Phases S) (r : ℝ) : Set (Set S.M) :=
  {Ω | ∃ b, 0 < b ∧ b ≤ r ∧ (Ω = S.cut b ∨ ∃ (σ : Sign) (θ : Sphere) (v : ℝ),
    Ω = {p ∈ S.cut b | -σ.val * Q.u σ (p,θ) ≤ -σ.val * v})}

open Classical in
/-- The quantity (B13') of a prefix, written on the slab. -/
def regionValue (Q : Phases S) (r : ℝ) : ℝ≥0∞ :=
  if IntegrableOn S.trilinear (S.cut r) S.dM then
    ⨆ Ω ∈ levelRegions Q r, ‖∫ p in Ω, S.trilinear p ∂S.dM‖ₑ else ⊤

theorem levelRegions_inc : levelRegions (Q.restrict h₀ hs) r =
    (fun Ω => S.inc h₀ hs ⁻¹' Ω) '' levelRegions Q r := by
  ext Ω
  constructor
  · rintro ⟨b,hb,hb',rfl | ⟨σ,θ,v,rfl⟩⟩
    · exact ⟨S.cut b,⟨b,hb,hb',Or.inl rfl⟩,rfl⟩
    · exact ⟨_,⟨b,hb,hb',Or.inr ⟨σ,θ,v,rfl⟩⟩,rfl⟩
  · rintro ⟨-,⟨b,hb,hb',rfl | ⟨σ,θ,v,rfl⟩⟩,rfl⟩
    · exact ⟨b,hb,hb',Or.inl rfl⟩
    · exact ⟨b,hb,hb',Or.inr ⟨σ,θ,v,rfl⟩⟩

theorem trilinear_cut {Ω : Set S.M} (hΩ : Ω ⊆ S.cut s) :
    (IntegrableOn (S.restrict h₀ hs).trilinear (S.inc h₀ hs ⁻¹' Ω) (S.restrict h₀ hs).dM ↔
      IntegrableOn S.trilinear Ω S.dM) ∧
    ∫ p in S.inc h₀ hs ⁻¹' Ω, (S.restrict h₀ hs).trilinear p ∂(S.restrict h₀ hs).dM =
      ∫ p in Ω, S.trilinear p ∂S.dM := by
  have he : MeasurableEmbedding (S.inc h₀ hs) := (S.inc_embedding h₀ hs).measurableEmbedding
  have hm := S.inc_volume h₀ hs
  have hf : (S.restrict h₀ hs).trilinear = S.trilinear ∘ S.inc h₀ hs :=
    funext (S.restrict_trilinear h₀ hs)
  have hν : (S.dM.restrict (S.cut s)).restrict Ω = S.dM.restrict Ω :=
    Measure.restrict_restrict_of_subset hΩ
  rw [hf]
  constructor
  · rw [hm.integrableOn_comp_preimage he,IntegrableOn,IntegrableOn,hν]
  · rw [← hν]
    exact hm.setIntegral_preimage_emb he _ _

theorem region_subset {Ω : Set S.M} (hΩ : Ω ∈ levelRegions Q r) : Ω ⊆ S.cut r := by
  obtain ⟨b,-,hb,rfl | ⟨σ,θ,v,rfl⟩⟩ := hΩ
  · exact preimage_mono (Icc_subset_Icc_right hb)
  · exact (sep_subset _ _).trans (preimage_mono (Icc_subset_Icc_right hb))

open Classical in
include hr in
theorem region_cut : regionValue (Q.restrict h₀ hs) r = regionValue Q r := by
  have hc : S.cut r ⊆ S.cut s := preimage_mono (Icc_subset_Icc_right hr)
  have h₁ : IntegrableOn (S.restrict h₀ hs).trilinear ((S.restrict h₀ hs).cut r)
      (S.restrict h₀ hs).dM ↔ IntegrableOn S.trilinear (S.cut r) S.dM :=
    (trilinear_cut h₀ hs hc).1
  refine ite_congr (propext h₁) (fun _ => ?_) fun _ => rfl
  rw [levelRegions_inc,iSup_image]
  exact biSup_congr fun Ω hΩ => congrArg _
    (trilinear_cut h₀ hs ((region_subset Q hΩ).trans hc)).2

open Classical in
theorem region_eq : S.Φ Q.fixed b13' h₀ hs = regionValue Q s := by
  refine Eq.trans ?_ (region_cut h₀ hs le_rfl Q)
  have hc : (S.restrict h₀ hs).cut s = univ := (S.restrict h₀ hs).cut_last
  have h₁ : Integrable (S.restrict h₀ hs).trilinear (S.restrict h₀ hs).dM ↔
      IntegrableOn (S.restrict h₀ hs).trilinear ((S.restrict h₀ hs).cut s)
        (S.restrict h₀ hs).dM := by
    rw [hc,integrableOn_univ]
  exact ite_congr (propext h₁) (fun _ => rfl) fun _ => rfl

end Faces

section Source

variable {B : Fin 3 × Pair → S.M → ℝ} (hB : S.SmoothPotential B)

include hB hr in
/-- The wave sources of the smooth potential and their spatial derivatives agree. -/
theorem source_cut (h : 0 < r) : sourceTerm (S.restrict h₀ hs) r = sourceTerm S r := by
  have hB' := NormalRecord.restrict_potential hB h₀ hs
  rw [sourceTerm_eq hB' (s := r) ⟨h.le,hr⟩,sourceTerm_eq hB ⟨h.le,hr.trans hs⟩]
  refine total_cut h₀ hs hr (S.prefix_grad h₀ hs (fun a => ?_) (box_entries_smooth hB))
  exact restrict_box S h₀ hs (hB.smooth a)

end Source

/-- The quantities `Φ_j(r)`, `j ∈ J_ref`, are unchanged if they are evaluated in the restriction of
the slab to `[0,s]`, for `0 < r ≤ s`. -/
theorem referenceValue_cut (Q : Phases S) {B : Fin 3 × Pair → S.M → ℝ} (hB : S.SmoothPotential B)
    (h : 0 < r) {j : ReferenceLabel} (hj : j ∈ ReferenceLabel.all) :
    referenceValue (Q.restrict h₀ hs) h hr j = referenceValue Q h (hr.trans hs) j := by
  have hB' := NormalRecord.restrict_potential hB h₀ hs
  have hA := S.restrict_A h₀ hs
  have hA₀ := S.restrict_A₀ h₀ hs
  have hg := S.prefix_grad h₀ hs hA₀ S.A₀_smooth
  have ht := S.prefix_time h₀ hs hA₀ S.A₀_smooth
  have hGB := S.prefix_grad h₀ hs (V := fun a => B a ∘ S.inc h₀ hs) (fun _ => rfl) hB.smooth
  have m {ι : Type} [Fintype ι] {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
      (hV : ∀ a, V a = U a ∘ S.inc h₀ hs) (p q : ℝ≥0∞) := mixed_cut h₀ hs hr hV p q
  simp only [ReferenceLabel.all,ReferenceLabel.trial,ReferenceLabel.outputs,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Slab.Φ_b1 _ _ h hr).trans ((m (S.restrict_R h₀ hs) ⊤ 2).trans (S.Φ_b1 _ h _).symm)
  · exact (flux_eq h hr (Q.restrict h₀ hs)).symm.trans ((flux_cut h₀ hs hr Q).trans
      (flux_eq h (hr.trans hs) Q))
  · exact (Slab.Φ_b3 _ _ h hr).trans ((congrArg₂ (· + ·) (m hA ⊤ 2)
      (m (S.prefix_full h₀ hs hA S.A_smooth) ⊤ 2)).trans (S.Φ_b3 _ h _).symm)
  · refine (Slab.Φ_b4 _ _ h hr).trans (Eq.trans ?_ (S.Φ_b4 _ h _).symm)
    rw [m hA₀,m hg,m hA₀,m hg,m (S.prefix_grad h₀ hs hg (Slab.grad_smooth S.A₀_smooth)),m ht,
      m (S.prefix_grad h₀ hs ht (Slab.time_smooth S.A₀_smooth))]
  · exact (scalar_eq (Q.restrict h₀ hs) h hr).symm.trans ((scalar_cut Q h hr hs).trans
      (scalar_eq Q h (hr.trans hs)))
  · exact (Slab.Φ_b11 _ _ h hr).trans ((m hA 2 7).trans (S.Φ_b11 _ h _).symm)
  · have h₁ : sourceTerm (S.restrict h₀ hs) r =
        ((S.restrict h₀ hs).restrict h hr).sourceNorm := dif_pos ⟨h,hr⟩
    have h₂ : sourceTerm S r = (S.restrict h (hr.trans hs)).sourceNorm := dif_pos ⟨h,hr.trans hs⟩
    exact h₁.symm.trans ((source_cut h₀ hs hr hB h).trans h₂)
  · exact (Slab.Φ_b5 _ _ h hr).trans ((total_cut h₀ hs hr (S.restrict_transportA h₀ hs)).trans
      (S.Φ_b5 _ h _).symm)
  · refine (hB'.Φ_b6 _ h hr).trans (Eq.trans ?_ (hB.Φ_b6 _ h _).symm)
    refine total_cut h₀ hs hr fun a => ?_
    rw [← S.restrict_contract h₀ hs]
    exact congrArg (fun G => (S.restrict h₀ hs).contract G a) (funext (S.prefix_grad h₀ hs
      (S.prefix_full h₀ hs (fun _ => rfl) hB.smooth) (Slab.full_smooth hB.smooth)))
  · refine (hB'.Φ_b7 _ h hr).trans (Eq.trans ?_ (hB.Φ_b7 _ h _).symm)
    refine total_cut h₀ hs hr fun a => ?_
    rw [← S.restrict_contractR h₀ hs]
    exact congrArg (fun G => (S.restrict h₀ hs).contractR G a) (funext hGB)
  · refine (Slab.Φ_b9 _ _ h hr).trans (Eq.trans ?_ (S.Φ_b9 _ h _).symm)
    rw [show (S.restrict h₀ hs).nullA = fun a => S.nullA a ∘ S.inc h₀ hs from
      funext (S.restrict_nullA h₀ hs)]
    exact S.restrict_dualNorm h₀ hs _ hr
  · refine (Slab.Φ_b10 _ _ h hr).trans (Eq.trans ?_ (S.Φ_b10 _ h _).symm)
    rw [show (S.restrict h₀ hs).crossA = fun a => S.crossA a ∘ S.inc h₀ hs from
      funext (S.restrict_crossA h₀ hs)]
    exact S.restrict_dualNorm h₀ hs _ hr
  · exact (hB'.Φ_b12 _ h hr).trans ((m hGB 2 7).trans (hB.Φ_b12 _ h _).symm)
  · exact (region_eq h hr (Q.restrict h₀ hs)).trans ((region_cut h₀ hs hr Q).trans
      (region_eq h (hr.trans hs) Q).symm)

end Curvature.LowReference.FramedReference
