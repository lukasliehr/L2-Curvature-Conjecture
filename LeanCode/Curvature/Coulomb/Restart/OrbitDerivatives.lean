import Curvature.Coulomb.Restart.WindowOrbit

/-!
# Spatial derivatives of a family with smooth translations

For Lemma `st:fd043-1:window-implicit`. When `(t,z) ↦ τ_z u(t)` is smooth with values in `X`, the
derivatives in `z` at the origin are smooth paths in `X` whose continuous representatives are the
classical partial derivatives of the representatives of `u(t)`. Consequently the representatives
are smooth and their gradients are smooth paths in every `Hᵐ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Shift

open Harmonic (X)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (HasWeakPartial L2Class axis classicalGradient)
open Connection (Buffer.Path)
open Connection.Buffer (H Tuple zero path_singleton)
open Weighted (JetIndex Index degree)
open Mixed (derivs unitIndex)
open Window (SobolevPath path_linear path_congr lift_path)

section Abstract

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ : X → Y →ₗᵢ[ℝ] Y}
    {w : ℝ → Y} {J : Set ℝ}

theorem orbit_slice (h : ContDiffOn ℝ ∞ (fun y : ℝ × X => σ y.2 (w y.1)) (J ×ˢ univ)) {t : ℝ}
    (ht : t ∈ J) : ContDiff ℝ ∞ fun z => σ z (w t) := by
  rw [← contDiffOn_univ]
  exact h.comp (f := fun z : X => (t, z)) (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ => ⟨ht, mem_univ _⟩

/-- The derivative of the translations at the origin in a fixed direction. -/
def orbitStep (σ : X → Y →ₗᵢ[ℝ] Y) (w : ℝ → Y) (e : X) (t : ℝ) : Y :=
  fderiv ℝ (fun z => σ z (w t)) 0 e

theorem orbitStep_shift (hσ : ∀ y z v, σ y (σ z v) = σ (y + z) v)
    (h : ContDiffOn ℝ ∞ (fun y : ℝ × X => σ y.2 (w y.1)) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J)
    (e z : X) : σ z (orbitStep σ w e t) = fderiv ℝ (fun z => σ z (w t)) z e := by
  have h₀ := ((orbit_slice h ht).differentiable (by simp) 0).hasFDerivAt
  have h₁ : HasFDerivAt (fun y : X => y - z) (ContinuousLinearMap.id ℝ X) z :=
    (hasFDerivAt_id z).sub_const z
  have h₂ : HasFDerivAt (fun y => σ y (w t)) (fderiv ℝ (fun z => σ z (w t)) 0) (z - z) := by
    rwa [sub_self]
  have h₃ := (σ z).toContinuousLinearMap.hasFDerivAt.comp z
    (HasFDerivAt.comp (g := fun y => σ y (w t)) (f := fun y : X => y - z) z h₂ h₁)
  have h₄ : (fun y => σ y (w t)) = (σ z).toContinuousLinearMap ∘
      (fun y => σ y (w t)) ∘ fun y : X => y - z := by
    funext y
    change σ y (w t) = σ z (σ (y - z) (w t))
    rw [hσ, add_sub_cancel]
  rw [← h₄] at h₃
  rw [h₃.fderiv]
  rfl

/-- The derivative in the translation parameter is again a family with smooth translations. -/
theorem orbitStep_smooth (hσ : ∀ y z v, σ y (σ z v) = σ (y + z) v)
    (h : ContDiffOn ℝ ∞ (fun y : ℝ × X => σ y.2 (w y.1)) (J ×ˢ univ)) (e : X) :
    ContDiffOn ℝ ∞ (fun y : ℝ × X => σ y.2 (orbitStep σ w e y.1)) (J ×ˢ univ) := by
  intro y hy
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun (p : ℝ × X) (x : X) => σ x (w p.1))
      ((J ×ˢ univ) ×ˢ univ) :=
    h.comp (f := fun q : (ℝ × X) × X => (q.1.1, q.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun q hq => ⟨hq.1.1, mem_univ _⟩
  have hd := (hf (y, y.2) ⟨hy, mem_univ _⟩).fderivWithin_apply (m := ∞) (g := fun p => p.2)
    (k := fun _ => e) contDiffWithinAt_snd contDiffWithinAt_const uniqueDiffOn_univ (by simp) hy
      (subset_univ _)
  refine hd.congr (fun p hp => ?_) ?_
  · rw [fderivWithin_univ]
    exact orbitStep_shift hσ h hp.1 e p.2
  · rw [fderivWithin_univ]
    exact orbitStep_shift hσ h hy.1 e y.2

theorem orbit_path {a b : ℝ} (h₀ : ∀ v, σ 0 v = v)
    (h : ContDiffOn ℝ ∞ (fun y : ℝ × X => σ y.2 (w y.1)) (Icc a b ×ˢ univ)) :
    Buffer.Path a b ⊤ w := by
  by_cases hab : a = b
  · subst hab
    exact path_singleton _ _ _
  · rw [Buffer.Path, if_neg hab]
    refine (h.comp (f := fun t : ℝ => (t, (0:X))) (contDiff_id.prodMk contDiff_const).contDiffOn
      fun t ht => ⟨ht, mem_univ _⟩).congr fun t _ => ?_
    exact (h₀ (w t)).symm

end Abstract

section Paths

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {a b : ℝ} {k : ℕ∞} {m : ℕ}

theorem path_pi {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ι → ℝ → Y} (h : ∀ α, Buffer.Path a b k (G α)) :
    Buffer.Path a b k fun t α => G α t := by
  by_cases hab : a = b
  · subst hab
    exact path_singleton _ _ _
  · rw [Buffer.Path, if_neg hab]
    refine contDiffOn_pi.mpr fun α => ?_
    have h' := h α
    rwa [Buffer.Path, if_neg hab] at h'

theorem mem_of_partials {v : Tuple m (L2Class 3 W)} {f : X → W} (hf : ContDiff ℝ ∞ f)
    (hv : ∀ α, ⇑(v α) =ᵐ[volume] derivs axis α.val f) : v ∈ H m W := by
  refine (H.mem_iff _).mpr fun α => ?_
  have h : ContDiffOn ℝ m f (⊤ : Weighted.Region) :=
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffOn
  have hw := (Sobolev.classical_weak h α.val (Weighted.mem_indices.mp α.property)).1
  rw [← Mixed.derivs_axis] at hw
  have hz := hv (zero m)
  rw [show (zero m).val = (0 : Index) from rfl, Mixed.derivs_zero] at hz
  exact hw.congr (ae_restrict_of_ae hz.symm) (ae_restrict_of_ae (hv α).symm)

/-- Smooth functions whose partial derivatives up to order `m` form paths of class `Cᵏ` in `L²`
form a path of class `Cᵏ` in `Hᵐ`. -/
theorem sobolevPath_of_partials (hab : a ≤ b) {f : ℝ → X → W}
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) {G : JetIndex m → ℝ → L2Class 3 W}
    (hG : ∀ α, Buffer.Path a b k (G α))
    (he : ∀ α, ∀ t ∈ Icc a b, ⇑(G α t) =ᵐ[volume] derivs axis α.val (f t)) :
    SobolevPath a b k m f := by
  classical
  let T (t : ℝ) : Tuple m (L2Class 3 W) := WithLp.toLp 1 fun α => G α t
  have hT : ∀ t ∈ Icc a b, T t ∈ H m W := fun t ht =>
    mem_of_partials (hf t ht) fun α => he α t ht
  have hp : Buffer.Path a b k T := path_linear (path_pi hG)
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : JetIndex m => L2Class 3 W)).symm.toContinuousLinearMap
  let F (t : ℝ) : H m W := if ht : t ∈ Icc a b then ⟨T t, hT t ht⟩ else 0
  have hF : ∀ t (ht : t ∈ Icc a b), F t = ⟨T t, hT t ht⟩ := fun t ht => dif_pos ht
  refine ⟨F, lift_path (H m W).subtypeₗᵢ hab (path_congr hab hp fun t ht => ?_), fun t ht => ?_⟩
  · exact congrArg Subtype.val (hF t ht)
  · rw [hF t ht]
    have h := he (zero m) t ht
    rwa [show (zero m).val = (0 : Index) from rfl, Mixed.derivs_zero] at h

/-- A gradient is a path in `Hᵐ` when its components are. -/
theorem sobolevPath_gradient {f : ℝ → X → W}
    (h : ∀ i, SobolevPath a b k m fun t x => fderiv ℝ (f t) x (axis i)) :
    SobolevPath a b k m fun t => classicalGradient (f t) := by
  let T (i : Fin 3) : W →L[ℝ] Form W :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => W).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => W) i)
  have hh := SobolevPath.sum Finset.univ fun i _ => (h i).linear (T i)
  refine hh.congr fun t _ => funext fun x => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans
    ?_).symm
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => W) hi.symm _
  · exact Pi.single_eq_same (M := fun _ : Fin 3 => W) j _

end Paths

section Family

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a b : ℝ}

/-- The translations of the family depend smoothly on time and on the translation. -/
def SmoothOrbit (a b : ℝ) (w : ℝ → Elliptic.X ℝ V) : Prop :=
  ContDiffOn ℝ ∞ (fun y : ℝ × X => shiftX y.2 (w y.1)) (Icc a b ×ˢ univ)

/-- The value of the continuous representative at a point. -/
def pointX (x : X) : Elliptic.X ℝ V →L[ℝ] V :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (boundedL V)

theorem pointX_apply (x : X) (v : Elliptic.X ℝ V) : pointX x v = v.representative x := rfl

variable {w : ℝ → Elliptic.X ℝ V} {t : ℝ}

theorem pointX_shift (x z : X) (v : Elliptic.X ℝ V) :
    pointX x (shiftX z v) = v.representative (x + z) := shiftX_representative z v x

/-- The continuous representatives are smooth. -/
theorem SmoothOrbit.representative (h : SmoothOrbit a b w) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (w t).representative := by
  have h₁ : ContDiff ℝ ∞ fun z => shiftX z (w t) := orbit_slice (Y := Elliptic.X ℝ V) h ht
  have h₂ : (w t).representative = pointX 0 ∘ fun z => shiftX z (w t) := funext fun z =>
    ((pointX_shift 0 z (w t)).trans (congrArg _ (zero_add z))).symm
  rw [h₂]
  exact (pointX (V := V) 0).contDiff.comp h₁

/-- The representative of the derivative of the translations is the partial derivative. -/
theorem SmoothOrbit.step_representative (h : SmoothOrbit a b w) (ht : t ∈ Icc a b) (e x : X) :
    (orbitStep (Y := Elliptic.X ℝ V) shiftX w e t).representative x =
      fderiv ℝ (w t).representative x e := by
  have h₁ : ContDiff ℝ ∞ fun z => shiftX z (w t) := orbit_slice (Y := Elliptic.X ℝ V) h ht
  have h₂ := (pointX (V := V) x).hasFDerivAt.comp 0 (h₁.differentiable (by simp) 0).hasFDerivAt
  have h₃ : HasFDerivAt (fun z : X => x + z) (ContinuousLinearMap.id ℝ X) 0 :=
    (hasFDerivAt_id 0).const_add x
  have h₄ : HasFDerivAt (w t).representative (fderiv ℝ (w t).representative x) (x + 0) := by
    rw [add_zero]
    exact ((h.representative ht).differentiable (by simp) x).hasFDerivAt
  have h₅ : HasFDerivAt (fun z => (w t).representative (x + z))
      (fderiv ℝ (w t).representative x) 0 := h₄.comp 0 h₃
  have h₆ : (fun z => (w t).representative (x + z)) = pointX x ∘ fun z => shiftX z (w t) :=
    funext fun z => (pointX_shift x z (w t)).symm
  rw [h₆] at h₅
  exact congrArg (fun T : X →L[ℝ] V => T e) (h₂.unique h₅)

/-- Every spatial derivative of the family is a family with smooth translations. -/
theorem SmoothOrbit.derivative {u : ℝ → Elliptic.X ℝ V} (h : SmoothOrbit a b u) (α : Index) :
    ∃ w : ℝ → Elliptic.X ℝ V, SmoothOrbit a b w ∧
      ∀ t ∈ Icc a b, (w t).representative = derivs axis α (u t).representative := by
  induction α using Mixed.index_induction with
  | base => exact ⟨u, h, fun t _ => (Mixed.derivs_zero axis _).symm⟩
  | step α i ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨orbitStep (Y := Elliptic.X ℝ V) shiftX w (axis i),
      orbitStep_smooth (Y := Elliptic.X ℝ V) shiftX_shiftX hw (axis i), fun t ht => ?_⟩
    funext x
    rw [hw.step_representative ht, he t ht, Connection.Buffer.step (r := degree α + 1)
      ((h.representative ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
        (Nat.lt_succ_self _)]

theorem SmoothOrbit.path (h : SmoothOrbit a b w) : Buffer.Path a b ⊤ w :=
  orbit_path (Y := Elliptic.X ℝ V) shiftX_zero h

/-- The weak gradient of an element of `X` with smooth representative is the classical one. -/
theorem gradient_classical {v : Elliptic.X ℝ V} (h : ContDiff ℝ ∞ v.representative) :
    ⇑v.gradient =ᵐ[volume] classicalGradient v.representative := by
  have h₁ : WeakGradient ⊤ v.representative v.gradient :=
    WeakGradient.congr_top v.weak v.representative_ae.symm .rfl
  have h₂ := Elliptic.classical_weak_gradient h
  have hi (i : Fin 3) : ∀ᵐ x, v.gradient x i = classicalGradient v.representative x i := by
    have he := (h₁.2 i).unique (h₂.2 i)
    rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at he
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext hx

/-- The gradients of the representatives form a smooth path in every `Hᵐ`. -/
theorem SmoothOrbit.gradient (hab : a ≤ b) (h : SmoothOrbit a b w) (m : ℕ) :
    SobolevPath a b ⊤ m fun t => classicalGradient (w t).representative := by
  choose y hy he using fun α : JetIndex m => h.derivative α.val
  refine sobolevPath_gradient fun i => ?_
  refine sobolevPath_of_partials hab (fun t ht => ?_)
    (G := fun α t => slot i (y α t).gradient) (fun α => ?_) fun α t ht => ?_
  · exact ((h.representative ht).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact path_linear (path_linear (hy α).path (Elliptic.X.gradientL ℝ V)) (slot i)
  · have hs := (hy α).representative ht
    have hc := h.representative ht
    filter_upwards [slot_ae i (y α t).gradient, gradient_classical hs] with x h₁ h₂
    rw [h₁, h₂]
    change fderiv ℝ (y α t).representative x (axis i) = _
    have hn (n : ℕ) : ContDiff ℝ n (w t).representative :=
      hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have h₃ : (fun x => fderiv ℝ (w t).representative x (axis i)) =
        derivs axis (unitIndex i) (w t).representative := funext fun x => by
      have h := Connection.Buffer.step (hn 1) (α := 0) (by simp [degree]) i x
      rw [zero_add, Mixed.derivs_zero] at h
      exact h.symm
    rw [he α t ht, h₃, Connection.Buffer.repeated (hn (1 + degree α.val))
      (by rw [Weighted.degree_unit]), add_comm,
      Connection.Buffer.step (hn (1 + degree α.val)) (by omega)]

end Family
end Curvature.Coulomb.Shift
