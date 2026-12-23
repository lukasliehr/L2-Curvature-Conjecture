import Curvature.Connection.Fermi.Gradients
import Curvature.LowReference.Calculus

/-!
# Recovery of all normalized jets

Lemma `st:fd180-8:normalized`. A smooth field with values in `L⁶` at each time whose spatial
gradient is a smooth path in every `H^m` belongs to `𝒩_I` with all its time derivatives. The
gradient and its weak derivative determine a path in the complete space `X` of functions with first
and second derivatives in `L²`. The evaluation of continuous representatives is bounded on `X` and
identifies the norm derivatives with the classical ones, so each of them has values in `L⁶`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (H Path)
open Connection.Fermi (EllipticPath)
open Coulomb.Window (SobolevPath bounded_slices graph_path gradientMap_weak iterated_linear
  lift_path path_congr path_linear)
open Coulomb.Window.Inclusions (forgetDecay)
open Harmonic (X)
open Sobolev (classicalGradient)
open Sobolev.Homogeneous (gradientClosure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {s b t : ℝ} {f : ChartPoint → V}

/-- A smooth field with values in `L⁶` whose gradient is a path in `H¹` is a path in `X`. -/
theorem elliptic_path (hsb : s ≤ b) (hf : ∀ t ∈ Icc s b, ContDiff ℝ ∞ fun x : X => f (t,x))
    (h₆ : ∀ t ∈ Icc s b, MemLp (fun x : X => f (t,x)) 6 volume)
    (hg : SobolevPath s b ⊤ 1 fun t x => spaceGradient f (t,x)) :
    EllipticPath s b ⊤ fun t x => f (t,x) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨G, hG, he⟩ := hg
  have hu (t : ℝ) (ht : t ∈ Icc s b) : ∃ u : Elliptic.DotH1 ℝ V,
      u.value =ᵐ[volume] (fun x : X => f (t,x)) ∧ u.gradient = H.value 1 (G t) := by
    have hm : MemLp (classicalGradient fun x : X => f (t,x)) 2 volume :=
      (Lp.memLp (H.value 1 (G t))).ae_eq (he t ht)
    obtain ⟨u, hu, hd⟩ := Sobolev.Homogeneous.exists_representative ℝ
      (classical_gradient ((hf t ht).of_le (by simp))) (h₆ t ht) hm
    exact ⟨u, hu, Lp.ext (hd.trans (he t ht).symm)⟩
  classical
  let y : ℝ → Sobolev.Homogeneous.Space ℝ V := fun t =>
    if ht : t ∈ Icc s b then Sobolev.Homogeneous.toCompletion ℝ V (hu t ht).choose else 0
  have hy (t : ℝ) (ht : t ∈ Icc s b) :
      y t = Sobolev.Homogeneous.toCompletion ℝ V (hu t ht).choose := dif_pos ht
  have hd (t : ℝ) (ht : t ∈ Icc s b) : (y t).val = H.value 1 (G t) := by
    rw [hy t ht]
    exact (hu t ht).choose_spec.2
  have hv (t : ℝ) (ht : t ∈ Icc s b) :
      Sobolev.Homogeneous.J ℝ (y t) =ᵐ[volume] fun x : X => f (t,x) := by
    rw [hy t ht, Sobolev.Homogeneous.DotH1.value_toCompletion]
    exact (hu t ht).choose_spec.1
  have hp : Path s b ⊤ y := lift_path (gradientClosure ℝ V).subtypeₗᵢ hsb
    (path_congr hsb (path_linear hG (H.value 1)) hd)
  obtain ⟨Y, hY, hb⟩ := graph_path (gradientClosure ℝ V).subtypeL hsb hp
    (path_linear hG (Coulomb.Window.gradientMap (Elliptic.Form V))) fun t ht => by
      have h := gradientMap_weak (G t)
      rw [← hd t ht] at h
      exact h
  refine ⟨Y, hY, fun t ht => ?_⟩
  have h : Elliptic.X.value (𝕜 := ℝ) (Y t) = Sobolev.Homogeneous.J ℝ (y t) :=
    congrArg (Sobolev.Homogeneous.J ℝ) (hb t ht)
  rw [h]
  exact hv t ht

/-- The value of the continuous representative at a point, as a bounded linear map on `X`. -/
def evaluate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (x : X) : Elliptic.X ℝ V →L[ℝ] V :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((forgetDecay V).comp (Elliptic.X.representativeL ℝ V))

theorem evaluate_apply (x : X) (u : Elliptic.X ℝ V) : evaluate V x u = u.representative x := rfl

/-- The norm derivatives of a path in `X` are represented by the classical time derivatives. -/
theorem elliptic_jet (hsb : s < b) (hf : ∀ t ∈ Icc s b, Continuous fun x : X => f (t,x))
    {Φ : ℝ → Elliptic.X ℝ V} (hΦ : Path s b ⊤ Φ)
    (he : ∀ t ∈ Icc s b, (Φ t).value =ᵐ[volume] fun x : X => f (t,x)) (k : ℕ)
    (ht : t ∈ Icc s b) : (iteratedDerivWithin k Φ (Icc s b) t).value =ᵐ[volume]
      fun x : X => ((timeDerivative s b)^[k] f) (t,x) := by
  have h (x : X) : (iteratedDerivWithin k Φ (Icc s b) t).representative x =
      ((timeDerivative s b)^[k] f) (t,x) := by
    rw [time_iterate, ← evaluate_apply,
      ← iterated_linear (uniqueDiffOn_Icc hsb) ((path_smooth hsb).mp hΦ) (evaluate V x) k ht]
    refine iteratedDerivWithin_congr (fun r hr => ?_) ht
    exact (congrFun ((Φ r).representative_unique (hf r hr) (he r hr).symm) x).symm
  exact (Elliptic.X.representative_ae _).symm.trans (.of_forall h)

omit [FiniteDimensional ℝ V] in
/-- The spatial gradient commutes with all time derivatives. -/
theorem iterate_gradient (hsb : s < b) (hf : ChartSmooth (window s b) f) (k : ℕ) :
    EqOn ((timeDerivative s b)^[k] (spaceGradient f))
      (spaceGradient ((timeDerivative s b)^[k] f)) (window s b) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (timeDerivative_congr ih hz).trans (time_gradient hsb (smooth_iterate hsb hf k) hz)

theorem ClassH.iterate (hsb : s < b) (hf : ClassH s b f) (k : ℕ) :
    ClassH s b ((timeDerivative s b)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.time hsb

theorem ClassB.iterate (hsb : s < b) (hf : ClassB s b f) (k : ℕ) :
    ClassB s b ((timeDerivative s b)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.time hsb

/-- Values in `L⁶` and all orders of the gradient give the class `𝒩_I`. -/
theorem ClassN.of_gradient (hsb : s < b) (hf : ChartSmooth (window s b) f)
    (h₆ : ∀ t ∈ Icc s b, MemLp (fun x : X => f (t,x)) 6 volume)
    (hg : ∀ m, SobolevPath s b ⊤ m fun t x => spaceGradient f (t,x)) : ClassN s b f where
  bounded := by
    have hs (t : ℝ) (ht : t ∈ Icc s b) : ContDiff ℝ ∞ fun x : X => f (t,x) := slice_smooth hf ht
    exact ⟨hf, bounded_slices hsb.le hs
      ((elliptic_path hsb.le hs h₆ (hg 1)).bounded fun t ht => (hs t ht).continuous) hg⟩
  gradient := ⟨smooth_gradient hsb hf, hg⟩
  six := h₆

/-- **Recovery of all normalized jets.** The field and all its time derivatives belong to `𝒩_I`.
The field is a smooth path in `Ḣ¹` and in `L⁶`, and in both spaces the norm derivatives are the
classical time derivatives. -/
theorem normalized_jets (hsb : s < b) (hf : ChartSmooth (window s b) f)
    (h₆ : ∀ t ∈ Icc s b, MemLp (fun x : X => f (t,x)) 6 volume)
    (hg : ∀ m, SobolevPath s b ⊤ m fun t x => spaceGradient f (t,x)) :
    (∀ k, ClassN s b ((timeDerivative s b)^[k] f)) ∧
    (∃ u : ℝ → Elliptic.DotH1 ℝ V, Path s b ⊤ u ∧ ∀ k, ∀ t ∈ Icc s b,
      (iteratedDerivWithin k u (Icc s b) t).value =ᵐ[volume]
          (fun x : X => ((timeDerivative s b)^[k] f) (t,x)) ∧
        (iteratedDerivWithin k u (Icc s b) t).gradient =ᵐ[volume]
          classicalGradient fun x : X => ((timeDerivative s b)^[k] f) (t,x)) ∧
    ∃ v : ℝ → Lp V 6 (volume : Measure X), Connection.Buffer.Path s b ⊤ v ∧
      ∀ k, ∀ t ∈ Icc s b, ⇑(iteratedDerivWithin k v (Icc s b) t) =ᵐ[volume]
        fun x : X => ((timeDerivative s b)^[k] f) (t,x) := by
  letI := FiniteDimensional.complete ℝ V
  have hN := ClassN.of_gradient hsb hf h₆ hg
  obtain ⟨Φ, hΦ, he⟩ := elliptic_path hsb.le (fun t ht => slice_smooth hf ht) h₆ (hg 1)
  have hc (t : ℝ) (ht : t ∈ Icc s b) : Continuous fun x : X => f (t,x) :=
    (slice_smooth hf ht).continuous
  have hj (k : ℕ) (t : ℝ) (ht : t ∈ Icc s b) := elliptic_jet hsb hc hΦ he k ht
  have hsm := (path_smooth hsb).mp hΦ
  let R : Elliptic.X ℝ V →L[ℝ] Elliptic.DotH1 ℝ V :=
    ((Sobolev.Homogeneous.equivalence ℝ V).toContinuousLinearEquiv :
      Sobolev.Homogeneous.Space ℝ V →L[ℝ] Elliptic.DotH1 ℝ V).comp
      (Elliptic.previousSlot (gradientClosure ℝ V).subtypeL)
  refine ⟨fun k => ⟨hN.toClassB.iterate hsb k, fun t ht => (Lp.memLp _).ae_eq (hj k t ht)⟩,
    ⟨fun t => R (Φ t), path_linear hΦ R, fun k t ht => ?_⟩,
    ⟨fun t => Elliptic.X.valueL ℝ V (Φ t), path_linear hΦ _, fun k t ht => ?_⟩⟩
  · have h₁ : iteratedDerivWithin k (fun t => R (Φ t)) (Icc s b) t =
        (iteratedDerivWithin k Φ (Icc s b) t).dot :=
      iterated_linear (uniqueDiffOn_Icc hsb) hsm R k ht
    have h₂ : (iteratedDerivWithin k Φ (Icc s b) t).dot.value =ᵐ[volume]
        fun x : X => ((timeDerivative s b)^[k] f) (t,x) := by
      rw [Elliptic.X.dot_value]
      exact hj k t ht
    rw [h₁]
    exact ⟨h₂, (homogeneous_norm h₂ (classical_gradient
      ((slice_smooth (smooth_iterate hsb hf k) ht).of_le (by simp)))).1⟩
  · have h₁ : iteratedDerivWithin k (fun t => Elliptic.X.valueL ℝ V (Φ t)) (Icc s b) t =
        (iteratedDerivWithin k Φ (Icc s b) t).value :=
      iterated_linear (uniqueDiffOn_Icc hsb) hsm (Elliptic.X.valueL ℝ V) k ht
    rw [h₁]
    exact hj k t ht

/-- The time derivative preserves the class `𝒩_I`. -/
theorem ClassN.time (hsb : s < b) (hf : ClassN s b f) : ClassN s b (timeDerivative s b f) :=
  (normalized_jets hsb hf.bounded.smooth hf.six hf.gradient.path).1 1

theorem ClassN.iterate (hsb : s < b) (hf : ClassN s b f) (k : ℕ) :
    ClassN s b ((timeDerivative s b)^[k] f) :=
  (normalized_jets hsb hf.bounded.smooth hf.six hf.gradient.path).1 k

end Curvature.LowReference
