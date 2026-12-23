import Curvature.Coulomb.Window.Products
import Curvature.Geometry.Frames
import Curvature.Optical.RegularizedLength.Scalar

/-!
# Differentiating the length of a vector-valued field

For `st:a15-coulomb:approximation`. In a smooth local orthonormal frame the squared length
is the square sum of the components. The connection terms cancel, because the connection
matrix of the frame is skew. Hence `√(|F|² + ε²) - ε` is smooth, and the length of its
differential is at most `|∇F|`, also at the zeros of `F`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X)
open Observer (OrthoFrame)
open Sequence.Bundle (eval rate)
open DivCurl.Recovery.Kato (regularize)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I M}

/-- A smooth orthonormal tangent frame near a point. -/
structure LocalFrame (g : BilinearField I M) (W : Set M) (E : Fin 3 → TangentField X M) : Prop where
  isOpen : IsOpen W
  smooth : ∀ j, SmoothOn (E j) W
  basis : ∀ q ∈ W, ∃ b : Basis (Fin 3) ℝ (TangentSpace I q), (∀ j, b j = E j q) ∧
    OrthoFrame (g q).toBilinForm b

theorem exists_local_frame (hg : IsRiemannian I g) (p : M) :
    ∃ W E, p ∈ W ∧ LocalFrame g W E := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  letI : IsContMDiffRiemannianBundle I ∞ X (fun x : M => TangentSpace I x) :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩
  let e := trivializationAt X (fun x : M => TangentSpace I x) p
  let w := orthonormalizedFrame (e.localFrame axes)
  obtain ⟨hw,hw'⟩ := orthonormalize_frame (e.isLocalFrameOn_localFrame_baseSet I ∞ axes)
  refine ⟨e.baseSet,w,mem_baseSet_trivializationAt X (fun x : M => TangentSpace I x) p,
    e.open_baseSet,fun j => hw.contMDiffOn j,fun q hq => ?_⟩
  let b := OrthonormalBasis.mk (hw' q hq) (hw.generating hq)
  have hb (j : Fin 3) : b.toBasis j = w j q := by
    rw [OrthonormalBasis.coe_toBasis]
    exact congrFun (OrthonormalBasis.coe_mk _ _) j
  refine ⟨b.toBasis,hb,fun j k => ?_⟩
  change g q (b.toBasis j) (b.toBasis k) = _
  rw [hb,hb]
  refine (congrArg (fun g' : BilinearField I M => g' q (w j q) (w k q))
    hg.bundleMetric_inner).symm.trans ?_
  exact orthonormal_iff_ite.mp (hw' q hq) j k

namespace LocalFrame

variable {W : Set M} {E : Fin 3 → TangentField X M} (h : LocalFrame g W E) {p : M} (hp : p ∈ W)
include h hp

/-- The connection matrix is skew. -/
theorem skew (hg : SmoothMetric I g) (v : TangentSpace I p) (j k : Fin 3) :
    g p (hg.vectorDerivative (E j) p v) (E k p) =
      -g p (hg.vectorDerivative (E k) p v) (E j p) := by
  let Y : TangentField X M := fun _ => v
  have hd (l : Fin 3) := ((h.smooth l).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hc := hg.cov_compatible Y (hd j) (hd k)
  have he : (fun q => g q (E j q) (E k q)) =ᶠ[𝓝 p] fun _ => if j = k then (1:ℝ) else 0 := by
    filter_upwards [h.isOpen.mem_nhds hp] with q hq
    obtain ⟨b,hb,ho⟩ := h.basis q hq
    rw [← hb,← hb]
    exact ho j k
  have hz : act Y (fun q => g q (E j q) (E k q)) p = 0 := by
    have hm := he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_const] at hm
    exact DFunLike.congr_fun hm v
  rw [hz,hg.symm p (E j p)] at hc
  exact eq_neg_of_add_eq_zero_left hc.symm

omit [IsManifold I ∞ M] h hp in
theorem expand {b : Basis (Fin 3) ℝ (TangentSpace I p)} (hb : ∀ j, b j = E j p)
    (ho : OrthoFrame (g p).toBilinForm b) (u : TangentSpace I p) :
    u = ∑ k, g p u (E k p) • b k := by
  have hr (k : Fin 3) : b.repr u k = g p u (E k p) := by
    conv_rhs => rw [← b.sum_repr u]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
      ← hb,smul_eq_mul]
    have hh (l : Fin 3) : g p (b l) (b k) = if l = k then 1 else 0 := ho l k
    simp only [hh,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  conv_lhs => rw [← b.sum_repr u]
  exact Finset.sum_congr rfl fun k _ => by rw [hr]

end LocalFrame

/-- A skew matrix acting on one slot has no contribution to the square sum. -/
theorem slot_cancel {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → κ → ℝ)
    (hA : ∀ a b, A a b = -A b a) (u : (Fin i → κ) → V) (j : Fin i) :
    ∑ J : Fin i → κ, ∑ k, A (J j) k * ⟪u (update J j k),u J⟫ = 0 := by
  let T : (Fin i → κ) × κ → ℝ := fun z => A (z.1 j) z.2 * ⟪u (update z.1 j z.2),u z.1⟫
  let σ : (Fin i → κ) × κ → (Fin i → κ) × κ := fun z => (update z.1 j z.2,z.1 j)
  have hσ : Involutive σ := fun z => by
    refine Prod.ext ?_ ?_
    · change update (update z.1 j z.2) j (z.1 j) = z.1
      rw [update_idem,update_eq_self]
    · change update z.1 j z.2 j = z.2
      rw [update_self]
  have hT (z) : T (σ z) = -T z := by
    change A (update z.1 j z.2 j) (z.1 j) *
      ⟪u (update (update z.1 j z.2) j (z.1 j)),u (update z.1 j z.2)⟫ = _
    rw [update_self,update_idem,update_eq_self,hA,real_inner_comm,neg_mul]
  have hs : ∑ z, T z = -∑ z, T z := by
    rw [← Finset.sum_neg_distrib,← Equiv.sum_comp (hσ.toPerm σ) T]
    exact Finset.sum_congr rfl fun z _ => hT z
  rw [← Fintype.sum_prod_type (f := T)]
  linarith

variable (hg : IsRiemannian I g) {U : Field M V i}

/-- Near a point the squared length is the square sum of smooth components. -/
theorem Smooth.length_sq_local (hU : Smooth U) {W : Set M} {E : Fin 3 → TangentField X M}
    (h : LocalFrame g W E) : (∀ q ∈ W, length hg U q ^ 2 =
      ∑ J : Fin i → Fin 3, ‖eval U (fun j => E (J j)) q‖ ^ 2) ∧
    ∀ J : Fin i → Fin 3, ContMDiffOn I 𝓘(ℝ, V) ∞ (eval U fun j => E (J j)) W := by
  constructor
  · intro q hq
    obtain ⟨b,hb,ho⟩ := h.basis q hq
    rw [length,Sequence.Bundle.length_sq hg ho]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [show b ∘ J = fun j => E (J j) q from funext fun j => hb _]
    rfl
  · intro J q hq
    exact (values_differentiable ((hU.regular W (subset_univ _) h.isOpen _
      fun j => h.smooth (J j)).contMDiffAt (h.isOpen.mem_nhds hq))).contMDiffWithinAt

theorem Smooth.length_sq_smooth (hU : Smooth U) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => length hg U x ^ 2 := by
  intro p
  obtain ⟨W,E,hp,h⟩ := exists_local_frame hg p
  obtain ⟨he,hs⟩ := hU.length_sq_local hg h
  have hc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun q => ∑ J : Fin i → Fin 3, ‖eval U (fun j => E (J j)) q‖ ^ 2) W :=
    contMDiffOn_finsetSum fun J _ => (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn (hs J)
  exact (hc.contMDiffAt (h.isOpen.mem_nhds hp)).congr_of_eventuallyEq
    (Filter.mem_of_superset (h.isOpen.mem_nhds hp) he)

/-- Metric compatibility: the derivative of the squared length. -/
theorem Smooth.length_sq_derivative (hU : Smooth U) (p : M) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace I p), OrthoFrame (g p).toBilinForm b ∧
      ∀ v : TangentSpace I p, mvfderiv I (fun x => length hg U x ^ 2) p v =
        2 * ∑ J : Fin i → Fin 3,
          ⟪cov hg.toSmoothMetric U p (Fin.cons v (b ∘ J)),U p (b ∘ J)⟫ := by
  obtain ⟨W,E,hp,h⟩ := exists_local_frame hg p
  obtain ⟨he,hs⟩ := hU.length_sq_local hg h
  obtain ⟨b,hb,ho⟩ := h.basis p hp
  refine ⟨b,ho,fun v => ?_⟩
  let f : (Fin i → Fin 3) → M → V := fun J => eval U fun j => E (J j)
  have hf (J) : MDifferentiableAt I 𝓘(ℝ, V) (f J) p :=
    ((hs J).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hbJ (J : Fin i → Fin 3) : (fun j => E (J j) p) = b ∘ J := funext fun j => (hb _).symm
  have hd : mvfderiv I (fun x => length hg U x ^ 2) p v =
      ∑ J, 2 * ⟪mvfderiv I (f J) p v,f J p⟫ := by
    have h₁ : mvfderiv I (fun x => length hg U x ^ 2) p =
        mvfderiv I (fun q => ∑ J, ‖f J q‖ ^ 2) p :=
      Filter.EventuallyEq.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))
        (Filter.mem_of_superset (h.isOpen.mem_nhds hp) he)
    have h₂ (J) : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun q => ‖f J q‖ ^ 2) p
        ((2 • innerSL ℝ (f J p)).comp (mfderiv I 𝓘(ℝ, V) (f J) p)) := by
      have hh := ((hasStrictFDerivAt_norm_sq (f J p)).hasFDerivAt.hasMFDerivAt).comp p
        (hf J).hasMFDerivAt
      exact hh
    have h₃ : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun q => ∑ J, ‖f J q‖ ^ 2) p
        (∑ J, (2 • innerSL ℝ (f J p)).comp (mfderiv I 𝓘(ℝ, V) (f J) p)) :=
      (Finset.sum_fn Finset.univ fun J q => ‖f J q‖ ^ 2) ▸
        HasMFDerivAt.sum (t := Finset.univ) fun J _ => h₂ J
    rw [h₁]
    refine (DFunLike.congr_fun h₃.mfderiv v).trans ?_
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    change (2 • innerSL ℝ (f J p)) (mvfderiv I (f J) p v) = _
    rw [two_smul,_root_.add_apply,innerSL_apply_apply,real_inner_comm,two_mul]
  have hA := h.skew hp hg.toSmoothMetric v
  have hr (J : Fin i → Fin 3) : mvfderiv I (f J) p v =
      cov hg.toSmoothMetric U p (Fin.cons v (b ∘ J)) +
        ∑ j, ∑ k, g p (hg.toSmoothMetric.vectorDerivative (E (J j)) p v) (E k p) •
          U p (b ∘ update J j k) := by
    have hrW : Sequence.Bundle.Regular V ∞ W U := hU.regular.mono (subset_univ W)
    have hh := Sequence.Bundle.derivative_apply hg.toSmoothMetric (flat M V) hrW h.isOpen hp v
      (fun j => E (J j)) fun j => h.smooth (J j)
    rw [Sequence.Bundle.derivative_restrict hg.toSmoothMetric (flat M V) hU.regular isOpen_univ
      (mem_univ p) (subset_univ W) h.isOpen hp,← hU.cov_eq] at hh
    rw [hbJ] at hh
    rw [hh,Sequence.Bundle.rate]
    change _ = mvfderiv I (f J) p v - _ + _
    rw [sub_add,eq_comm,sub_eq_self,sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbJ]
    conv_lhs => rw [LocalFrame.expand hb ho (hg.toSmoothMetric.vectorDerivative (E (J j)) p v)]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_update_smul]
    congr 2
    rw [comp_update]
  have hfp (J) : f J p = U p (b ∘ J) := congrArg (U p) (hbJ J)
  rw [hd,← Finset.mul_sum]
  congr 1
  simp only [hr,hfp,inner_add_left,sum_inner,real_inner_smul_left,Finset.sum_add_distrib]
  rw [add_eq_left,Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => slot_cancel _ hA (fun J => U p (b ∘ J)) j

end Curvature.Coulomb
