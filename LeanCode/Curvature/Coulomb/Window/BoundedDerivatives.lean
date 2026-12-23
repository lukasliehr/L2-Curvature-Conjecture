import Curvature.Coulomb.Window.Paths

/-!
# Bounded mixed derivatives and paths in the bounded spaces

Clause (2) of `st:fm043-1:window-data`. For a function smooth on the closed slab `[a,b] × ℝ³`,
boundedness of all coordinate time and space derivatives is the same as smoothness in time with
values in every `C_b^r`. The time difference quotients converge uniformly in space, since each
derivative has a bounded second time derivative.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X)
open Connection
open Connection.Buffer (Cb path_iff)
open Sobolev (axis MultiIndex)
open Mixed (derivs unitIndex)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}

/-- A uniform bound on the second derivative gives differentiability in the supremum norm. -/
theorem bounded_hasDeriv {K : Type*} [TopologicalSpace K] {u₀ u₁ : ℝ → K →ᵇ V} {u₂ : ℝ → K → V}
    {C : ℝ} (h₀ : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u₀ s x) (u₁ t x) (Icc a b) t)
    (h₁ : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u₁ s x) (u₂ t x) (Icc a b) t)
    (h₂ : ∀ t ∈ Icc a b, ∀ x, ‖u₂ t x‖ ≤ C) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt u₀ (u₁ t) (Icc a b) t := by
  have hl (s) (hs : s ∈ Icc a b) (x : K) : ‖u₁ s x - u₁ t x‖ ≤ |C| * ‖s - t‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => h₁ r hr x)
      (fun r hr => (h₂ r hr x).trans (le_abs_self C)) ht hs
  have hq (s) (hs : s ∈ Icc a b) : ‖u₀ s - u₀ t - (s - t) • u₁ t‖ ≤ |C| * ‖s - t‖ ^ 2 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    have hu : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hs
    have h := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => u₀ r x - r • u₁ t x) (f' := fun r => u₁ r x - u₁ t x) (C := |C| * ‖s - t‖)
      (fun r hr => ?_) (fun r hr => (hl r (hu hr) x).trans ?_) left_mem_uIcc right_mem_uIcc
    · calc _ = ‖u₀ s x - s • u₁ t x - (u₀ t x - t • u₁ t x)‖ := by
            refine congrArg norm ?_
            change u₀ s x - u₀ t x - (s - t) • u₁ t x = _
            module
        _ ≤ |C| * ‖s - t‖ * ‖s - t‖ := h
        _ = _ := by ring
    · refine ((h₀ r (hu hr) x).mono hu).sub ?_
      have hi := ((hasDerivAt_id' r).hasDerivWithinAt (s := uIcc t s)).smul_const (u₁ t x)
      rwa [one_smul] at hi
    · exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) (abs_nonneg C)
  refine hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.IsBigO.trans_isLittleO
    (g := fun s : ℝ => ‖s - t‖ ^ 2) (Asymptotics.IsBigO.of_bound |C| ?_)
    ((Asymptotics.isLittleO_pow_sub_sub t one_lt_two).mono nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [norm_pow,norm_norm] using hq s hs

section Slab

variable {f g : ℝ × X → V} {z : ℝ × X}

/-- The derivative `∂_t^q ∂_x^α f` on the closed slab. -/
def mixed (a b : ℝ) (f : ℝ × X → V) (q : ℕ) (α : MultiIndex 3) (z : ℝ × X) : V :=
  iteratedDerivWithin q (fun s => derivs axis α (fun y : X => f (s,y)) z.2) (Icc a b) z.1

private theorem slab_unique (hab : a < b) : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set X)) :=
  (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ

private theorem partial_smooth (hab : a < b) (h : ContDiffOn ℝ ∞ g (Icc a b ×ˢ univ))
    (v : ℝ × X) : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ g (Icc a b ×ˢ univ) z v)
      (Icc a b ×ˢ univ) :=
  (h.fderivWithin (slab_unique hab) (by simp)).clm_apply contDiffOn_const

private theorem time_partial (h : ContDiffOn ℝ ∞ g (Icc a b ×ˢ univ))
    (hz : z ∈ Icc a b ×ˢ (univ : Set X)) : HasDerivWithinAt (fun s => g (s,z.2))
      (fderivWithin ℝ g (Icc a b ×ˢ univ) z (1,0)) (Icc a b) z.1 := by
  have hl : HasDerivWithinAt (fun s : ℝ => (s,z.2)) ((1:ℝ),(0:X)) (Icc a b) z.1 :=
    (hasDerivWithinAt_id z.1 (Icc a b)).prodMk (hasDerivWithinAt_const z.1 (Icc a b) z.2)
  have hm : MapsTo (fun s : ℝ => (s,z.2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun _ hs => ⟨hs,mem_univ _⟩
  exact (h.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hl hm

private theorem space_partial (h : ContDiffOn ℝ ∞ g (Icc a b ×ˢ univ))
    (hz : z ∈ Icc a b ×ˢ (univ : Set X)) (v : X) :
    fderiv ℝ (fun y => g (z.1,y)) z.2 v = fderivWithin ℝ g (Icc a b ×ˢ univ) z (0,v) := by
  have hd := (h.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hl : HasFDerivWithinAt (fun y : X => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ X) univ z.2 :=
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
  have hm : MapsTo (fun y : X => (z.1,y)) univ (Icc a b ×ˢ univ) := fun y _ => ⟨hz.1,mem_univ y⟩
  have hc := (hd.comp z.2 hl hm).hasFDerivAt univ_mem
  exact congrArg (fun L : X →L[ℝ] V => L v) hc.fderiv

theorem spatial_smooth (hab : a < b) (h : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) (α : MultiIndex 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => derivs axis α (fun y : X => f (z.1,y)) z.2)
      (Icc a b ×ˢ univ) := by
  induction α using Mixed.index_induction with
  | base => simpa only [Mixed.derivs_zero] using h
  | step α i ih =>
    refine (partial_smooth hab ih (0,axis i)).congr fun z hz => ?_
    have hs : ContDiffOn ℝ ∞ (fun y : X => f (z.1,y)) univ :=
      h.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hz.1,mem_univ _⟩
    rw [Mixed.derivs_step axis hs isOpen_univ α i (mem_univ z.2)]
    exact space_partial ih hz (axis i)

theorem mixed_smooth (hab : a < b) (h : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) (q : ℕ)
    (α : MultiIndex 3) : ContDiffOn ℝ ∞ (mixed a b f q α) (Icc a b ×ˢ univ) := by
  induction q with
  | zero => exact (spatial_smooth hab h α).congr fun z _ => by rw [mixed,iteratedDerivWithin_zero]
  | succ q ih =>
    refine (partial_smooth hab ih (1,0)).congr fun z hz => ?_
    rw [mixed,iteratedDerivWithin_succ]
    exact (time_partial ih hz).derivWithin (uniqueDiffOn_Icc hab z.1 hz.1)

theorem mixed_hasDeriv (hab : a < b) (h : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) (q : ℕ)
    (α : MultiIndex 3) {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    HasDerivWithinAt (fun s => mixed a b f q α (s,x)) (mixed a b f (q+1) α (t,x)) (Icc a b) t := by
  have hd := time_partial (mixed_smooth hab h q α) (z := (t,x)) ⟨ht,mem_univ x⟩
  have he : mixed a b f (q+1) α (t,x) =
      fderivWithin ℝ (mixed a b f q α) (Icc a b ×ˢ univ) (t,x) (1,0) := by
    rw [mixed,iteratedDerivWithin_succ]
    exact hd.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [he]
  exact hd

/-- Smoothness in time into every `C_b^r` means that all mixed derivatives are bounded. -/
theorem bounded_derivatives_iff [CompleteSpace V] (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) :
    (∀ r, BoundedPath a b ⊤ r fun t x => f (t,x)) ↔
      ∀ q α, ∃ C, ∀ t ∈ Icc a b, ∀ x : X, ‖mixed a b f q α (t,x)‖ ≤ C := by
  constructor
  · intro h q α
    obtain ⟨F,hF,he⟩ := h (Weighted.degree α)
    obtain ⟨u,hu⟩ := (path_iff hab).mp hF
    let β : JetIndex (Weighted.degree α) := ⟨α,Weighted.mem_indices.mpr le_rfl⟩
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((Cb.read β).continuous.comp_continuousOn (hu.continuous q le_top))
    refine ⟨C,fun t ht x => ?_⟩
    let L : Cb (Weighted.degree α) V →L[ℝ] V :=
      (BoundedContinuousFunction.evalCLM ℝ x).comp (Cb.read β)
    have hj : Time.IsJet (Icc a b) ⊤ (fun s => derivs axis α (fun y : X => f (s,y)) x)
        fun j s => L (u j s) := by
      refine ⟨fun s hs => ?_,fun j hj => L.continuous.comp_continuousOn (hu.continuous j hj),
        fun j hj s hs => L.hasFDerivAt.comp_hasDerivWithinAt s (hu.derivative j hj s hs)⟩
      change Cb.read β (u 0 s) x = derivs axis α (fun y : X => f (s,y)) x
      rw [hu.base hs,Cb.represents,he s hs]
    rw [mixed,← hj.eq_iterated (uniqueDiffOn_Icc hab) q le_top ht]
    exact ((Cb.read β (u q t)).norm_coe_le_norm x).trans (hC t ht)
  · intro h r
    choose C hC using h
    have hc (q α t) (ht : t ∈ Icc a b) : Continuous fun x : X => mixed a b f q α (t,x) :=
      continuousOn_univ.mp ((mixed_smooth hab hf q α).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ _ => ⟨ht,mem_univ _⟩)
    let p : ℕ → MultiIndex 3 → ℝ → X →ᵇ V := fun q α t => if ht : t ∈ Icc a b then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => mixed a b f q α (t,x))
        (hc q α t ht) (C q α) (hC q α t ht) else 0
    have hp (q α t) (ht : t ∈ Icc a b) (x : X) : p q α t x = mixed a b f q α (t,x) := by
      change (if ht : t ∈ Icc a b then _ else _ : X →ᵇ V) x = _
      rw [dif_pos ht]
      rfl
    have hd (q α t) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (p q α) (p (q+1) α t) (Icc a b) t := by
      have hs (q s) (hs : s ∈ Icc a b) (x : X) :
          HasDerivWithinAt (fun s => p q α s x) (p (q+1) α s x) (Icc a b) s := by
        rw [hp (q+1) α s hs]
        exact (mixed_hasDeriv hab hf q α hs x).congr (fun r hr => hp q α r hr x) (hp q α s hs x)
      exact bounded_hasDeriv (u₂ := fun t x => p (q+2) α t x) (C := C (q+2) α) (hs q) (hs (q+1))
        (fun s hs x => (congrArg norm (hp _ _ _ hs x)).trans_le (hC _ _ _ hs x)) ht
    let u : ℕ → ℝ → Buffer.Tuple r (X →ᵇ V) := fun q t => WithLp.toLp 1 fun α => p q α.val t
    have hu (q t) (ht : t ∈ Icc a b) : HasDerivWithinAt (u q) (u (q+1) t) (Icc a b) t :=
      (PiLp.continuousLinearEquiv 1 ℝ fun _ : JetIndex r => X →ᵇ V).symm.hasFDerivAt
        |>.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mpr fun α => hd q α.val t ht)
    have hm (t) (ht : t ∈ Icc a b) : u 0 t ∈ Cb r V := by
      refine Cb.mem (f := fun x => f (t,x)) (contDiffOn_univ.mp ((hf.comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨ht,mem_univ _⟩).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl r))) fun α => funext fun x => ?_
      change p 0 α.val t x = _
      rw [hp 0 α.val t ht,mixed,iteratedDerivWithin_zero]
    classical
    let F : ℝ → Cb r V := fun t => if ht : t ∈ Icc a b then ⟨u 0 t,hm t ht⟩ else 0
    have hF (t) (ht : t ∈ Icc a b) : (F t : Buffer.Tuple r (X →ᵇ V)) = u 0 t := by
      change ((if ht : t ∈ Icc a b then _ else _ : Cb r V) : Buffer.Tuple r (X →ᵇ V)) = _
      rw [dif_pos ht]
    haveI : CompleteSpace (Cb r V) := Cb.complete
    refine ⟨F,lift_path (Cb r V).subtypeₗᵢ hab.le ((path_iff hab).mpr ⟨u,
      ⟨fun t ht => (hF t ht).symm,fun q _ t ht => (hu q t ht).continuousWithinAt,
        fun q _ t ht => hu q t ht⟩⟩),fun t ht => ?_⟩
    funext x
    change (F t : Buffer.Tuple r (X →ᵇ V)) (Buffer.zero r) x = _
    rw [hF t ht]
    change p 0 0 t x = _
    rw [hp 0 0 t ht,mixed,iteratedDerivWithin_zero,Mixed.derivs_zero]

end Slab
end Curvature.Coulomb.Window
