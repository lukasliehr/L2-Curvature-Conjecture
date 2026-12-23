import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Taylor series under an integral

Analytic part of `st:fm149-1:parametric` and `st:fd149-1:annular-smooth`. A family with integrable
bounds for its first `m` parameter derivatives on an open set has an integral of class `C^m`, and
each derivative is the integral of the derivative. The order `m` may be infinite. The derivatives
in the parameter of a jointly smooth map are jointly continuous.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Restart.Completed.Annular

variable {Y E B : Type*} [MeasurableSpace Y] {ν : Measure Y} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] {O : Set E} {G : E → Y → B} {m : ℕ∞}

/-- The derivatives through order `m` in the parameter are measurable and have integrable bounds
which are uniform on `O`. -/
structure Dominated (ν : Measure Y) (O : Set E) (m : ℕ∞) (G : E → Y → B) : Prop where
  smooth : ∀ᵐ y ∂ν, ContDiffOn ℝ m (fun x => G x y) O
  measurable : ∀ j : ℕ, (j:ℕ∞) ≤ m → ∀ x ∈ O,
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ j (fun z => G z y) x) ν
  bound : ∀ j : ℕ, (j:ℕ∞) ≤ m → ∃ b : Y → ℝ, Integrable b ν ∧
    ∀ᵐ y ∂ν, ∀ x ∈ O, ‖iteratedFDeriv ℝ j (fun z => G z y) x‖ ≤ b y

namespace Dominated

variable (h : Dominated ν O m G)
include h

theorem integrable {j : ℕ} (hj : (j:ℕ∞) ≤ m) {x : E} (hx : x ∈ O) :
    Integrable (fun y => iteratedFDeriv ℝ j (fun z => G z y) x) ν := by
  obtain ⟨b,hb,hG⟩ := h.bound j hj
  exact hb.mono' (h.measurable j hj x hx) (hG.mono fun y hy => hy x hx)

theorem taylor (hO : IsOpen O) : HasFTaylorSeriesUpToOn m (fun x => ∫ y, G x y ∂ν)
    (fun x j => ∫ y, iteratedFDeriv ℝ j (fun z => G z y) x ∂ν) O where
  zero_eq x hx := by
    have hi := h.integrable (j := 0) (by simp) hx
    rw [ContinuousMultilinearMap.curry0,ContinuousMultilinearMap.integral_apply hi]
    rfl
  fderivWithin j hj x hx := by
    have hj' : (j:ℕ∞) < m := by exact_mod_cast hj
    have hs : ((j+1:ℕ):ℕ∞) ≤ m := by
      rw [Nat.cast_add,Nat.cast_one]
      exact Order.add_one_le_of_lt hj'
    obtain ⟨b,hb,hG⟩ := h.bound (j+1) hs
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) B
    have hi := h.integrable hs hx
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := ν) (s := O) (x₀ := x)
      (F := fun x y => iteratedFDeriv ℝ j (fun z => G z y) x)
      (F' := fun x y => L (iteratedFDeriv ℝ (j+1) (fun z => G z y) x)) (bound := b)
      (hO.mem_nhds hx) ((hO.eventually_mem hx).mono fun z hz => h.measurable j hj'.le z hz)
      (h.integrable hj'.le hx) (L.continuous.comp_aestronglyMeasurable hi.1)
      (hG.mono fun y hy z hz => (L.norm_map _).trans_le (hy z hz)) hb
      (h.smooth.mono fun y hy z hz => ?_)
    · have he : ∫ y, L (iteratedFDeriv ℝ (j+1) (fun z => G z y) x) ∂ν =
          L (∫ y, iteratedFDeriv ℝ (j+1) (fun z => G z y) x ∂ν) :=
        ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
          (E := ContinuousMultilinearMap ℝ (fun _ : Fin (j+1) => E) B)
          (F := E →L[ℝ] E [×j]→L[ℝ] B) L.toContinuousLinearEquiv _
      rw [he] at hd
      exact hd.hasFDerivWithinAt
    · have ht := (hy.ftaylorSeriesWithin hO.uniqueDiffOn).fderivWithin j hj z hz
      have he := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun z => G z y) j hO
      have he' := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun z => G z y) (j+1) hO hz
      have ht' := ht.congr (fun w hw => (he hw).symm) (he hz).symm
      simp only [ftaylorSeriesWithin,Nat.succ_eq_add_one,he'] at ht'
      exact ht'.hasFDerivAt (hO.mem_nhds hz)
  cont j hj x hx := by
    have hj' : (j:ℕ∞) ≤ m := by exact_mod_cast hj
    obtain ⟨b,hb,hG⟩ := h.bound j hj'
    refine tendsto_integral_filter_of_dominated_convergence b
      (eventually_mem_nhdsWithin.mono fun z hz => h.measurable j hj' z hz)
      (eventually_mem_nhdsWithin.mono fun z hz => hG.mono fun y hy => hy z hz) hb ?_
    refine h.smooth.mono fun y hy => ?_
    have hc := hy.continuousOn_iteratedFDerivWithin hj hO.uniqueDiffOn
    exact (hc.congr fun w hw => (iteratedFDerivWithin_of_isOpen j hO hw).symm) x hx

/-- The integral has class `C^m`. -/
theorem contDiffOn (hO : IsOpen O) : ContDiffOn ℝ m (fun x => ∫ y, G x y ∂ν) O :=
  (h.taylor hO).contDiffOn

/-- Every derivative through order `m` is the integral of the derivative. -/
theorem iteratedFDeriv_integral (hO : IsOpen O) {j : ℕ} (hj : (j:ℕ∞) ≤ m) {x : E} (hx : x ∈ O) :
    iteratedFDeriv ℝ j (fun x => ∫ y, G x y ∂ν) x =
      ∫ y, iteratedFDeriv ℝ j (fun z => G z y) x ∂ν := by
  rw [← iteratedFDerivWithin_of_isOpen j hO hx]
  exact ((h.taylor hO).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj)
    hO.uniqueDiffOn hx).symm

end Dominated

/-- Parameter derivatives of a map which is smooth on an open subset of a product. -/
theorem partial_continuousOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : E × Z → B} {S : Set (E × Z)} (hS : IsOpen S) (hΦ : ContDiffOn ℝ m Φ S) {j : ℕ}
    (hj : (j:ℕ∞) ≤ m) :
    ContinuousOn (fun w : E × Z => iteratedFDeriv ℝ j (fun x => Φ (x,w.2)) w.1) S := by
  have hj' : ((j:ℕ∞):ℕ∞ω) ≤ m := by exact_mod_cast hj
  have hc := hΦ.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj) hS.uniqueDiffOn
  let C : ContinuousMultilinearMap ℝ (fun _ : Fin j => E × Z) B →L[ℝ] E [×j]→L[ℝ] B :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ => ContinuousLinearMap.inl ℝ E Z
  refine (C.continuous.comp_continuousOn hc).congr fun w hw => ?_
  let τ : E × Z := (0,w.2)
  let T : Set (E × Z) := (fun v => v + τ) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_id.add continuous_const)
  have hs : ContDiff ℝ m (fun v : E × Z => v + τ) := contDiff_id.add contDiff_const
  have hg : ContDiffOn ℝ m (fun v => Φ (v + τ)) T := hΦ.comp hs.contDiffOn fun _ h => h
  let L := ContinuousLinearMap.inl ℝ E Z
  have hx : L w.1 ∈ T := by
    change ((w.1,(0:Z)) + (0,w.2) : E × Z) ∈ S
    simpa using hw
  have hf : (fun x => Φ (x,w.2)) = (fun v => Φ (v + τ)) ∘ L := by
    funext x
    change Φ (x,w.2) = Φ ((x,(0:Z)) + (0,w.2))
    simp
  have h₁ := L.iteratedFDerivWithin_comp_right hg hT.uniqueDiffOn
    (hT.preimage L.continuous).uniqueDiffOn hx (i := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j (hT.preimage L.continuous) hx,
    iteratedFDerivWithin_of_isOpen j hT hx,iteratedFDeriv_comp_add_right] at h₁
  have hz : L w.1 + τ = w := by
    change ((w.1,(0:Z)) + (0,w.2) : E × Z) = w
    simp
  rw [hz] at h₁
  rw [hf,h₁,Function.comp_apply,iteratedFDerivWithin_of_isOpen j hS hw]
  rfl

end Curvature.Restart.Completed.Annular
