import Curvature.Coulomb.Window.Inclusions.Potential
import Curvature.LowReference.ConnectionClasses

/-!
# The normalized matrix potential

Lemma `st:fd180-8:potential`. The metric, the frame and the mixed connection matrices of the data
satisfy the hypotheses of the normalized potential on a framed window with `(a,b) = (Λ⁻¹,Λ)`. This
gives for every entry exactly one class in the homogeneous energy space at each time, and smooth
representatives with gradient paths in every `H^m`. Hence the matrices belong to `𝒩`. The matrices
`𝗆 B_i` are skew by uniqueness, since `𝗆 A_l` is skew and the equation is linear in the source.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Matrix Topology Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection (sign)
open Coulomb (Mat₃)
open Coulomb.Window (EnergyPath FramedFields MetricPath Represents WeakPoisson alternating
  frameCurl)
open Elliptic.WindowEnergy (Energy)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Sobolev (Gradient HasWeakGradient axis classicalGradient)
open Strategy.NormalGraph (metricArray)

theorem epsilon_alternating (i j l : Fin 3) : WeylArray.epsilon i j l = alternating i j l := by
  unfold WeylArray.epsilon
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | (rw [if_pos (by decide)]; norm_num [alternating])
    | (rw [if_neg (by decide), if_pos (by decide)]; norm_num [alternating])
    | (rw [if_neg (by decide), if_neg (by decide)]; norm_num [alternating])

/-- An element of the energy space is determined by its class in `L⁶`. -/
theorem energy_ext {u v : Energy} (h : u.value = v.value) : u = v := Subtype.ext h

/-- The weak equation of a leaf is linear. -/
theorem LeafPoisson.smul {S : ℝ} {B : Framed S} {t : ℝ} {f u : X → ℝ} (h : LeafPoisson B t f u)
    (c : ℝ) : LeafPoisson B t (fun x => c * f x) fun x => c * u x := by
  obtain ⟨h₆, G, hG, hm, he⟩ := h
  refine ⟨h₆.const_mul c, fun x => c • G x, ⟨(h₆.const_mul c).locallyIntegrable (by norm_num)
    |>.locallyIntegrableOn _, fun j => Sobolev.HasWeakDeriv.smul (hG.2 j) c⟩, hm.const_smul c,
      fun φ hφ hc => ?_⟩
  have h₁ (x : X) : inversePairing B t x (c • G x) (classicalGradient φ x) =
      c * inversePairing B t x (G x) (classicalGradient φ x) := by
    simp only [inversePairing, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [h₁, mul_assoc]
  rw [integral_const_mul, integral_const_mul, he φ hφ hc]

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ)

/-! ### The hypotheses on the framed window -/

theorem metric_form (z : ChartPoint) (u v : X) :
    u.ofLp ⬝ᵥ metricArray D.toFramed z.1 z.2 *ᵥ v.ofLp = D.g z u v := by
  rw [metric_sum D.toFramed]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem metric_path : MetricPath 0 S Λ⁻¹ Λ (metricArray D.toFramed) where
  lower := inv_pos.mpr (zero_lt_one.trans_le D.one)
  order := (inv_le_one_of_one_le₀ D.one).trans D.one
  smooth t ht := slice_smooth (smooth_metric D.toFramed) ht
  symm t ht x := by
    ext p q
    exact D.symmetric (t,x) ⟨ht, mem_univ _⟩ _ _
  bounds t ht x v := by
    rw [D.metric_form (t,x) v v]
    exact D.comparison (t,x) ⟨ht, mem_univ _⟩ v
  bounded := D.metric_class.bounded.path
  gradient := D.metric_class.gradient.path

theorem column_class (j : Fin 3) : ClassB 0 S fun z => (D.e j.succ z).2 :=
  D.frame_class.linear (LinearMap.toContinuousLinearMap (Coulomb.column j))

/-- The data satisfy the hypotheses of the normalized potential on `[0,S]`. -/
theorem framed_fields : FramedFields 0 S Λ⁻¹ Λ (metricArray D.toFramed)
    (fun j t x => (D.e j.succ (t,x)).2) (fun l t x => D.A l.succ (t,x)) where
  metric := D.metric_path
  smooth_frame j _ ht := slice_smooth (D.column_class j).bounded.smooth ht
  orthonormal t ht x j l :=
    (D.metric_form (t,x) _ _).trans (D.spatial_ortho ⟨ht, mem_univ _⟩ j l)
  smooth_entry l α β _ ht := slice_smooth (D.connection_entry l α β).smooth ht
  frame j := (D.column_class j).bounded.path
  frame_gradient j := (D.column_class j).gradient.path
  entry l α β := (D.connection_entry l α β).path

theorem curl_source {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) (α β : Fin 4) :
    curl D.toFramed i (t,x) α β = frameCurl (fun j t x => (D.e j.succ (t,x)).2)
      (fun l t x => D.A l.succ (t,x) α β) i t x := by
  rw [curl, Matrix.of_apply, frameCurl]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [epsilon_alternating]
  refine congrArg _ ?_
  have hz : (t,x) ∈ slab S := ⟨ht, mem_univ _⟩
  have hd := congrFun (D.slice_dx (f := D.spatial (l,α,β)) (D.A_smooth _ _ _) ht) x
  change _ = fderiv ℝ (fun y : X => D.spatial (l,α,β) (t,y)) x (D.e j.succ (t,x)).2
  rw [hd, Optical.Lapse.Fields.d, D.e_succ hz j]
  rfl

/-- The equation on a leaf in the energy space of the framed window. -/
theorem leafPoisson_weak {t : ℝ} (ht : t ∈ Icc 0 S) {f u : X → ℝ} :
    LeafPoisson D.toFramed t f u ↔ ∃ w : Energy, w.value =ᵐ[volume] u ∧
      WeakPoisson (metricArray D.toFramed t) f w := by
  rw [leafPoisson_iff D.toFramed ht]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [D.metric_path.weak_iff ht]
  rfl

/-! ### The entries -/

/-- The solution of one entry, its uniqueness and its smooth representative in `𝒩`. -/
theorem entry_potential (i : Fin 3) (α β : Fin 4) : ∃ (w : ℝ → Energy) (u : ChartPoint → ℝ),
    ClassN 0 S u ∧ ∀ t ∈ Icc 0 S, (fun x : X => u (t,x)) =ᵐ[volume] (w t).value ∧
      ∀ v : Energy, WeakPoisson (metricArray D.toFramed t)
        (fun x => curl D.toFramed i (t,x) α β) v ↔ v = w t := by
  obtain ⟨w, h₁, h₂, h₃, h₄⟩ :=
    Coulomb.Window.normalized_potential D.framed_fields D.length.le i α β
  choose! u hu using fun t ht => (h₂ t ht).1.exists
  have hR : Represents 0 S w u := hu
  have hs := ((h₄ D.length).2.2 u hR).1
  refine ⟨w, fun z => u z.1 z.2, ClassN.of_gradient D.length ((smooth_iff D.length).mpr hs)
    (fun t ht => (Lp.memLp (w t).value).ae_eq (hu t ht).2.symm) (fun m => ?_), fun t ht =>
      ⟨(hu t ht).2, fun v => ?_⟩⟩
  · obtain ⟨G, hG, he⟩ := h₃.gradient m
    exact ⟨G, hG, fun t ht => (he t ht).trans (h₃.gradient_ae hR ht).symm⟩
  · rw [show (fun x => curl D.toFramed i (t,x) α β) = _ from
      funext fun x => D.curl_source ht x i α β]
    exact ⟨(h₁ t ht).2.1 v, fun h => h ▸ (h₁ t ht).1⟩

/-- Two solutions on a leaf with continuous values are equal. -/
theorem leaf_unique {t : ℝ} (ht : t ∈ Icc 0 S) (i : Fin 3) (α β : Fin 4) {u v : X → ℝ}
    (hu : LeafPoisson D.toFramed t (fun x => curl D.toFramed i (t,x) α β) u)
    (hv : LeafPoisson D.toFramed t (fun x => curl D.toFramed i (t,x) α β) v)
    (cu : Continuous u) (cv : Continuous v) : u = v := by
  obtain ⟨w, _, _, hw⟩ := D.entry_potential i α β
  obtain ⟨a, ha, ha'⟩ := (D.leafPoisson_weak ht).mp hu
  obtain ⟨b, hb, hb'⟩ := (D.leafPoisson_weak ht).mp hv
  have h₁ := ((hw t ht).2 a).mp ha'
  have h₂ := ((hw t ht).2 b).mp hb'
  rw [h₁] at ha
  rw [h₂] at hb
  exact continuous_unique cu cv (ha.symm.trans hb)

/-- The lowered source is skew in the matrix indices. -/
theorem curl_skew {z : ChartPoint} (hz : z ∈ slab S) (i : Fin 3) (α β : Fin 4) :
    sign α * curl D.toFramed i z α β = -(sign β * curl D.toFramed i z β α) := by
  have h (j l : Fin 3) : sign α * D.d D.spatial (j,l,α,β) z =
      -(sign β * D.d D.spatial (j,l,β,α) z) := by
    have he : EqOn (fun y => sign α * D.spatial (l,α,β) y)
        (fun y => -(sign β * D.spatial (l,β,α) y)) (slab S) := fun y hy =>
      D.Aform_skew hy (D.e l.succ y) α β
    have hd (γ δ : Fin 4) : DifferentiableWithinAt ℝ (D.spatial (l,γ,δ)) (slab S) z :=
      (D.A_smooth l.succ γ δ).differentiableOn (by simp) z hz
    have hf := congrArg (fun T : ChartPoint →L[ℝ] ℝ => T (D.e j.succ z))
      (fderivWithin_congr he (he hz))
    have h₁ := ((hd α β).hasFDerivWithinAt.const_mul (sign α)).fderivWithin (D.unique z hz)
    have h₂ : fderivWithin ℝ (fun y => -(sign β * D.spatial (l,β,α) y)) (slab S) z =
        -(sign β • fderivWithin ℝ (D.spatial (l,β,α)) (slab S) z) :=
      ((hd β α).hasFDerivWithinAt.const_mul (sign β)).neg.fderivWithin (D.unique z hz)
    rw [h₁, h₂] at hf
    exact hf
  simp only [curl, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination WeylArray.epsilon i j l * h j l

/-! ### The matrix potential -/

section Uniqueness

variable {P Q : Fin 3 → ChartPoint → Connection.Mat}

/-- Potentials with continuous slices are equal on the slab. -/
theorem potential_unique (hP : IsPotential D.toFramed P) (hQ : IsPotential D.toFramed Q)
    (cP : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => P i (t,x))
    (cQ : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => Q i (t,x)) (i : Fin 3) :
    EqOn (P i) (Q i) (slab S) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  ext α β
  exact congrFun (D.leaf_unique ht i α β (hP t ht i α β) (hQ t ht i α β)
    ((cP i t ht).matrix_elem α β) ((cQ i t ht).matrix_elem α β)) x

/-- The matrices `𝗆 B_i` of a potential with continuous slices are skew. -/
theorem potential_skew (hP : IsPotential D.toFramed P)
    (cP : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => P i (t,x)) (i : Fin 3) {z : ChartPoint}
    (hz : z ∈ slab S) :
    (Matrix.diagonal sign * P i z)ᵀ = -(Matrix.diagonal sign * P i z) := by
  obtain ⟨t, x⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  have hc (γ δ : Fin 4) : Continuous fun x : X => P i (t,x) γ δ := (cP i t ht).matrix_elem γ δ
  have hs (α β : Fin 4) : (fun y : X => sign α * (-(sign β * P i (t,y) β α))) =
      fun y => P i (t,y) α β := by
    refine D.leaf_unique ht i α β ?_ (hP t ht i α β)
      (continuous_const.mul (continuous_const.mul (hc β α)).neg) (hc α β)
    have h := (hP t ht i β α).smul (-(sign α * sign β))
    have h₁ : (fun y : X => -(sign α * sign β) * curl D.toFramed i (t,y) β α) =
        fun y => curl D.toFramed i (t,y) α β := funext fun y => by
      have h₂ := D.curl_skew (z := (t,y)) ⟨ht, mem_univ _⟩ i α β
      have h₃ := Connection.sign_mul α
      linear_combination -(sign α) * h₂ + curl D.toFramed i (t,y) α β * h₃
    rw [h₁] at h
    refine cast (congrArg _ (funext fun y => ?_)) h
    ring
  ext α β
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    ← congrFun (hs β α) x]
  linear_combination -(sign α * P i (t,x) α β) * Connection.sign_mul β

end Uniqueness

attribute [local instance] Harmonic.InteriorHessian.frobeniusInner

/-- **Lemma** `st:fd180-8:potential`. At every time there is exactly one triple of real 4-by-4
matrices of `Ḣ¹` classes that solves the weak equation `-Δ_{g(t)} B_i = (curl A)_i` in mixed
entries. The classes have a unique smooth representative on the product, which is itself a solution.
It belongs to `𝒩`, and each `𝗆 B_i` is skew. Uniqueness needs only that the slices are
continuous. -/
theorem matrix_potential :
    (∀ t ∈ Icc 0 S, ∃! W : Fin 3 → Fin 4 → Fin 4 → Energy, ∀ i α β,
      LeafPoisson D.toFramed t (fun x => curl D.toFramed i (t,x) α β) (W i α β).value) ∧
    ∃ P : Fin 3 → ChartPoint → Connection.Mat, IsPotential D.toFramed P ∧
      (∀ i, ChartSmooth (window 0 S) (P i)) ∧
      (∀ t ∈ Icc 0 S, ∀ W : Fin 3 → Fin 4 → Fin 4 → Energy, (∀ i α β, LeafPoisson D.toFramed t
        (fun x => curl D.toFramed i (t,x) α β) (W i α β).value) →
          ∀ i α β, (W i α β).value =ᵐ[volume] fun x => P i (t,x) α β) ∧
      (∀ Q : Fin 3 → ChartPoint → Connection.Mat, IsPotential D.toFramed Q →
        (∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => Q i (t,x)) →
          ∀ i, EqOn (Q i) (P i) (window 0 S)) ∧
      (∀ i, ClassN 0 S (P i)) ∧
      ∀ i, ∀ z ∈ slab S, (Matrix.diagonal sign * P i z)ᵀ = -(Matrix.diagonal sign * P i z) := by
  choose w u hN hw using D.entry_potential
  have hW (t : ℝ) (ht : t ∈ Icc 0 S) (W : Fin 3 → Fin 4 → Fin 4 → Energy) (h : ∀ i α β,
      LeafPoisson D.toFramed t (fun x => curl D.toFramed i (t,x) α β) (W i α β).value)
      (i : Fin 3) (α β : Fin 4) : W i α β = w i α β t := by
    obtain ⟨v, hv, hv'⟩ := (D.leafPoisson_weak ht).mp (h i α β)
    have h₁ : v = W i α β := energy_ext (Lp.ext hv)
    exact h₁ ▸ ((hw i α β t ht).2 v).mp hv'
  constructor
  · exact fun t ht => ⟨fun i α β => w i α β t, fun i α β => (D.leafPoisson_weak ht).mpr
      ⟨_, .rfl, ((hw i α β t ht).2 _).mpr rfl⟩, fun W h =>
        funext fun i => funext fun α => funext fun β => hW t ht W h i α β⟩
  · let P : Fin 3 → ChartPoint → Connection.Mat := fun i z => Matrix.of fun α β => u i α β z
    have hP : IsPotential D.toFramed P := fun t ht i α β => (D.leafPoisson_weak ht).mpr
      ⟨_, (hw i α β t ht).1.symm, ((hw i α β t ht).2 _).mpr rfl⟩
    have hC (i : Fin 3) : ClassN 0 S (P i) := ClassN.matrix_iff.mpr fun α β => hN i α β
    have cP (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 S) : Continuous fun x : X => P i (t,x) :=
      (slice_smooth (hC i).bounded.smooth ht).continuous
    exact ⟨P, hP, fun i => (hC i).bounded.smooth,
      fun t ht W h i α β => hW t ht W h i α β ▸ (hw i α β t ht).1.symm,
      fun Q hQ cQ => D.potential_unique hQ hP cQ cP, hC,
      fun i z hz => D.potential_skew hP cP i hz⟩

end JetData

end Curvature.LowReference
