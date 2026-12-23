import Curvature.Optical.SignedFaces.Connection
import Curvature.Optical.SignedFaces.NormalTrace
import Curvature.Optical.SignedFaces.Predicates.Statement

/-!
# Optical traces on the fixed signed family

`st:strichartz-energy-bridge:fixed-optical:traces`. For a uniform normal product with the bound `η`
of the connection array on the slices and signed faces with first energies of size `h` and curvature
data of size `(K,η)`, the section norms of `θ, ∇_P b, V(b), Γ` in `L²` and `L⁴` and the `L³` norms
of `DL` and `DV` on the faces are at most `C (h + η)`. On every positive-length restriction the
bounds `(Ht)`, `(H4)`, `(H1)` hold with the same number, the restricted family satisfies (H1)–(H5)
and the pair of phases satisfies (P1)–(P4). The constants depend on `K` only.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere planeAt)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)
open Strichartz (frameH)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D)

/-- The displayed bounds on every full face: the sum of the section norms of `θ, ∇_P b, V(b), Γ` in
`L²` and `L⁴` at every time of `[0,S]`, and the `L³` norms of `DL` and `DV`. -/
structure OpticalBounds (E : ℝ) : Prop where
  sections : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S,
    ∑ j, eLpNorm (W.hessianSize σ θ j) 2 (W.area σ θ v t) +
      ∑ j, eLpNorm (W.hessianSize σ θ j) 4 (W.area σ θ v t) ≤ ENNReal.ofReal E
  derivatives : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
      eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ ENNReal.ofReal E

variable {W} in
theorem OpticalBounds.mono {E E' : ℝ} (h : W.OpticalBounds E) (hE : E ≤ E') :
    W.OpticalBounds E' where
  sections σ θ v t ht := (h.sections σ θ v t ht).trans (ENNReal.ofReal_le_ofReal hE)
  derivatives σ θ v := (h.derivatives σ θ v).trans (ENNReal.ofReal_le_ofReal hE)

/-- The bounds in `(Ht)` and `(H4)` for `H_{ik} = e_i(e_k u_σ)` and the bound (H1) of the
derivatives on a restriction to `[r,s]`. -/
def RestrictedBounds {r s : ℝ} (hrs : r < s)
    (hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier) (E : ℝ) : Prop :=
  let K := Time.Domain.closedInterval hrs
  let B := D.cutting hrs hK
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let F := D.framed_slab hrs hK
  ∀ σ : Sign, (Strichartz.Inputs.hessianTrace F (W.restricted_phase σ hrs hK) ≤
      ENNReal.ofReal E ∧ Strichartz.Inputs.Ht F (W.restricted_phase σ hrs hK) ∧
      Strichartz.Inputs.H4 F (W.restricted_phase σ hrs hK) E.toNNReal) ∧
    ∀ (θ : Sphere) (v : ℝ), let H := W.restrictedFace σ θ v hrs hK
      eLpNorm (H.face.derivativeLength H.face.L) 3 H.face.faceMeasure +
        eLpNorm (H.face.derivativeLength H.face.Nfield) 3 H.face.faceMeasure ≤ ENNReal.ofReal E

/-- The statement on a singleton `{t}`: the bulk norms vanish and the section bound of the Hessian
holds at the retained time. -/
structure SingletonBounds (t E : ℝ) : Prop where
  hessian_face : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) (i k : Fin 3),
    eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) 4
      ((W.faceMeasure σ θ v).restrict (window D t t)) = 0
  derivatives : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 ((W.faceMeasure σ θ v).restrict (window D t t)) = 0 ∧
      eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3
        ((W.faceMeasure σ θ v).restrict (window D t t)) = 0
  hessian_trace : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) (i k : Fin 3),
    eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) 2 (W.area σ θ v t) ≤ ENNReal.ofReal E

section Sum
variable {W} {K h η : ℝ}

/-- Half of the numerical factor of the displayed bounds. -/
def sectionCost (K : ℝ) : ℝ := arrayConstant + normalCost K

theorem sectionCost_pos (hK : 1 ≤ K) : 0 < sectionCost K :=
  add_pos arrayConstant_pos (normalCost_pos hK)

variable (hK : 1 ≤ K) (hh : h ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) 1)
    (hΓ : D.ConnectionBound η) (hF : ∀ σ θ v, W.FirstEnergies σ θ v h)
    (hC : ∀ σ θ v, Nonempty (W.CurvatureData σ θ v K η))
include hK hh hη hΓ hF hC

/-- One number bounds, for `p = 2, 4`, the section norms of `θ, ∇_P b, V(b), Γ`. -/
theorem hessian_sections {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) (σ : Sign) (θ : Sphere) (v : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 S) : ∑ j, eLpNorm (W.hessianSize σ θ j) q (W.area σ θ v t) ≤
      ENNReal.ofReal (sectionCost K * (h+η)) := by
  obtain ⟨C⟩ := hC σ θ v
  have h₁ := normal_trace (hF σ θ v) C hq ht
  have h₂ : eLpNorm (gammaSize D) q (W.area σ θ v t) ≤ ENNReal.ofReal (arrayConstant * η) := by
    rcases hq with rfl | rfl
    · exact W.connection_trace σ θ hΓ le_rfl (by norm_num) ht
    · exact W.connection_trace σ θ hΓ (by norm_num) le_rfl ht
  have h₃ : ∑ j : Fin 3, eLpNorm (W.sectionSize σ θ (Fin.castAdd 5 j)) q (W.area σ θ v t) ≤
      ENNReal.ofReal (normalCost K * (h+η)) := by
    refine le_trans ?_ h₁
    rw [Fin.sum_univ_add (a := 3) (b := 5)]
    exact le_self_add
  have hn := (normalCost_pos hK).le
  have ha := arrayConstant_pos.le
  rw [Fin.sum_univ_castSucc]
  refine (add_le_add h₃ h₂).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hn (add_nonneg hh.1 hη.1)) (mul_nonneg ha hη.1),
    sectionCost]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg ha hh.1])

omit hK hΓ in
/-- The same number bounds the section norms of `χ, κ, d, k, a`. -/
theorem observer_sections {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) (σ : Sign) (θ : Sphere) (v : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    ∑ i : Fin 5, eLpNorm (W.sectionSize σ θ (Fin.natAdd 3 i)) q (W.area σ θ v t) ≤
      ENNReal.ofReal (sectionCost K * (h+η)) := by
  obtain ⟨C⟩ := hC σ θ v
  refine le_trans ?_ ((normal_trace (hF σ θ v) C hq ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (add_nonneg hh.1 hη.1))))
  · rw [Fin.sum_univ_add (a := 3) (b := 5)]
    exact le_add_self
  · rw [sectionCost]
    linarith [arrayConstant_pos]

theorem optical_bounds : W.OpticalBounds (6*sectionCost K*(h+η)) := by
  have hc := (sectionCost_pos hK).le
  have hs : 0 ≤ sectionCost K * (h+η) := mul_nonneg hc (add_nonneg hh.1 hη.1)
  constructor
  · intro σ θ v t ht
    refine (add_le_add (hessian_sections hK hh hη hΓ hF hC (.inl rfl) σ θ v ht)
      (hessian_sections hK hh hη hΓ hF hC (.inr rfl) σ θ v ht)).trans ?_
    rw [← ENNReal.ofReal_add hs hs]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro σ θ v
    have hw := W.null_derivatives σ θ (v := v) (fun q hq t ht =>
      observer_sections hh hη hF hC hq σ θ v ht) univ
    rw [Measure.restrict_univ] at hw
    exact hw.trans (ENNReal.ofReal_le_ofReal (by linarith))

end Sum

/-- **Proposition** `st:strichartz-energy-bridge:fixed-optical:traces`. The constant of the short
faces is numerical, the others depend on `K` only. -/
theorem optical_traces : ∃ Ctr : ℝ, 1 ≤ Ctr ∧ ∀ K : ℝ, 1 ≤ K → ∃ C C₁ : ℝ, 0 < C ∧ 1 ≤ C₁ ∧
    ∀ {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D) {h η : ℝ}, h ∈ Icc (0:ℝ) 1 →
      η ∈ Icc (0:ℝ) 1 → D.ConnectionBound η → (∀ σ θ v, W.FirstEnergies σ θ v h) →
      (∀ σ θ v, Nonempty (W.CurvatureData σ θ v K η)) →
      W.OpticalBounds (C*(h+η)) ∧
      (∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
        W.RestrictedBounds hrs (Icc_subset_Icc h₀ hs) (C*(h+η)) ∧
        W.RestrictedConditions hrs (Icc_subset_Icc h₀ hs) C₁ Ctr ∧
        let K := Time.Domain.closedInterval (h₀.trans_lt hrs)
        let hK : K.carrier ⊆ D.times.carrier := Icc_subset_Icc le_rfl hs
        let B := D.cutting (h₀.trans_lt hrs) hK
        letI := B.charts
        letI := B.manifold
        letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
        letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
        (W.prefixPair (h₀.trans_lt hrs) hK ⟨h₀,hrs.le⟩).Bounds C₁) ∧
      (∀ t ∈ Icc 0 S, W.SingletonBounds t (C*(h+η))) ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → h ≤ C₀*η → W.OpticalBounds (C*(1+C₀)*η) := by
  obtain ⟨Ctr,h₁,key⟩ := trace_predicates
  refine ⟨Ctr,h₁,fun K hK => ?_⟩
  have hc := sectionCost_pos hK
  refine ⟨6*sectionCost K,max 2 (max (2*(6*sectionCost K)) Ctr),by positivity,
    one_le_two.trans (le_max_left _ _),?_⟩
  intro S Λ D W h η hh hη hΓ hF hC
  have hb := optical_bounds hK hh hη hΓ hF hC
  have hM : 6*(sectionCost K*(h+η)) = 6*sectionCost K*(h+η) := by ring
  have hs := fun (q : ℝ≥0∞) (hq : q = 2 ∨ q = 4) (σ : Sign) (θ : Sphere) (v t : ℝ)
    (ht : t ∈ Icc 0 S) => hessian_sections hK hh hη hΓ hF hC hq σ θ v ht
  have h₂ : 6*sectionCost K*(h+η) ≤ 2*(6*sectionCost K) := by
    nlinarith [hh.2,hη.2]
  refine ⟨hb,fun {r s} h₀ hrs hsS => ⟨fun σ => ⟨?_,fun θ v => ?_⟩,?_⟩,fun t ht => ⟨?_,?_,?_⟩,
    fun C₀ hC₀ hC₁ => hb.mono ?_⟩
  · have ht := W.restricted_hessian σ hrs (Icc_subset_Icc h₀ hsS) hs
    rw [hM] at ht
    exact ht
  · exact W.restricted_derivatives hrs _ (hb.derivatives σ θ v)
  · exact key W (by positivity) (fun σ θ v => (hb.derivatives σ θ v).trans
      (ENNReal.ofReal_le_ofReal h₂)) h₀ hrs hsS
  · exact fun σ θ v i k => W.singleton_norm σ θ _ 4 t
  · exact fun σ θ v => ⟨W.singleton_norm σ θ _ 3 t,W.singleton_norm σ θ _ 3 t⟩
  · intro σ θ v i k
    rw [← hM]
    exact (W.frame_hessian hs σ θ v i k).1 t ht
  · have hx : h + η ≤ (1+C₀)*η := by linarith
    calc 6*sectionCost K*(h+η) ≤ 6*sectionCost K*((1+C₀)*η) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 6*sectionCost K*(1+C₀)*η := by ring

end Curvature.Optical.SignedFaces
