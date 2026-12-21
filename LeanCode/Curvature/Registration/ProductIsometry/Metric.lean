import Curvature.Registration.ProductIsometry.Smooth

/-!
# The lapse and spatial metric determine the full product metric

For `st:P0-match:causal:local` and `st:zp-s030:strip`, decompose
a tangent vector into the real-clock velocity and the image of a
label vector. The chain rule for within-derivatives carries the time
column even at an upper cap where the inward coordinate is reversed.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace L] [ChartedSpace X L] [IsManifold S ∞ L]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × L → M}
    (P : Parametrization I g J t F)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ L] in
def column (_P : Parametrization I g J t F) (s : J) (x : L) (a : ℝ)
    (v : TangentSpace S x) : TangentSpace I (F (s.val,x)) :=
  a • normalVelocity I g t (F (s.val,x)) +
    (show TangentSpace I (F (s.val,x)) from mfderiv S I (ambient F s.val) x v)

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

include h in
theorem column_surjective (s : J) (x : L) (v : TangentSpace I (F (s.val,x))) :
    ∃ a w, P.column s x a w = v := by
  let p := F (s.val,x)
  let a := mvfderiv I t p v
  let z := v - a • normalVelocity I g t p
  have hh : mvfderiv I t p z = 0 := by
    rw [show z = _ from rfl,map_sub,map_smul,h.slab.metric.normalVelocity_clock
      (h.slab.timelike p),smul_eq_mul,mul_one]
    exact sub_self _
  have hm : z ∈ LinearMap.range (mfderiv S I (inclusion J t s) (P.map s x)).toLinearMap := by
    rw [h.slab.tangent_eq_ker]
    exact hh
  obtain ⟨y,hy⟩ := hm
  obtain ⟨w,hw⟩ := (P.derivative_bijective h s x).2 y
  refine ⟨a,w,?_⟩
  have hw' : mfderiv S I (ambient F s.val) x w = z := by
    refine (DFunLike.congr_fun (P.tangent h s x) w).trans ?_
    exact (congrArg (mfderiv S I (inclusion J t s) (P.map s x)) hw).trans hy
  exact (congrArg (a • normalVelocity I g t p + ·) hw').trans (add_sub_cancel _ _)

include h in
omit [IsManifold S ∞ L] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem product_pair (s : J) (x : L) (a b : ℝ) (v w : TangentSpace S x) :
    g (F (s.val,x)) (P.column s x a v) (P.column s x b w) =
      -(P.rate x s.val)^2 * a * b + P.metric s.val x v w := by
  let p := F (s.val,x)
  let T := normalVelocity I g t p
  let B : TangentSpace S x →L[ℝ] TangentSpace I p := mfderiv S I (ambient F s.val) x
  have hT : g p T T = -(P.rate x s.val)^2 := by
    unfold T
    rw [normalVelocity,map_smul (g p),smul_apply,map_smul,
      h.slab.unit,smul_eq_mul,smul_eq_mul]
    change lapse I g t p * (lapse I g t p * -1) = -(lapse I g t p)^2
    ring
  have ho (y) : g p T (B y) = 0 := by
    have hz : mvfderiv I t p (B y) = 0 := by
      unfold B
      rw [P.tangent h]
      exact h.slab.dt_slice s (P.map s x) (mfderiv S S (P.map s) x y)
    unfold T
    rw [normalVelocity,map_smul (g p),smul_apply,h.slab.metric.normal_orthogonal hz,
      smul_zero]
  have ho' (y) : g p (B y) T = 0 := (h.slab.metric.symm p _ _).trans (ho y)
  change g p (a • T + B v) (b • T + B w) = _ + g p (B v) (B w)
  rw [map_add (g p),add_apply,map_smul (g p),smul_apply,map_add,map_add,map_smul,map_smul,hT,ho,ho']
  simp only [smul_eq_mul]
  ring

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ N]
    {f : BilinearField I' N} {u : N → ℝ} {G : ℝ × L → N}
    (Q : Parametrization I' f J u G)
    {ψ : N → M} (hψ : ContMDiff I' I ∞ ψ) (he : ∀ (s : J) x, ψ (G (s.val,x)) = F (s.val,x))

include Q P hψ he in
omit [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem velocity_map (s : J) (x : L) :
    mfderiv I' I ψ (G (s.val,x)) (normalVelocity I' f u (G (s.val,x))) =
      normalVelocity I g t (F (s.val,x)) := by
  have heq : EqOn (ψ ∘ fun r => G (r,x)) (fun r => F (r,x)) J.carrier :=
    fun r hr => he ⟨r,hr⟩ x
  have hd := mfderiv_comp_mfderivWithin s.val (hψ.mdifferentiable (by simp) _)
    ((Q.path_regular x).mdifferentiableOn one_ne_zero _ s.property)
    (J.uniqueDiff.uniqueMDiffOn _ s.property)
  have hc : (mfderivWithin R I (ψ ∘ fun r => G (r,x)) J.carrier s.val : ℝ →L[ℝ] E) =
      (mfderivWithin R I (fun r => F (r,x)) J.carrier s.val : ℝ →L[ℝ] E) :=
    mfderivWithin_congr_of_mem (I := R) (I' := I) heq s.property
  rw [← Q.path_velocity s.property x,← P.path_velocity s.property x]
  exact DFunLike.congr_fun (hd.symm.trans hc) (1:ℝ)

include hψ he in
omit [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem column_map (s : J) (x : L) (a : ℝ) (v : TangentSpace S x) :
    mfderiv I' I ψ (G (s.val,x)) (Q.column s x a v) = P.column s x a v := by
  have heq : ψ ∘ ambient G s.val = ambient F s.val := funext (he s)
  have hd : (mfderiv S I (ψ ∘ ambient G s.val) x : TangentSpace S x →L[ℝ] E) =
      (mfderiv S I (ambient F s.val) x : TangentSpace S x →L[ℝ] E) := by rw [heq]
  rw [mfderiv_comp x (hψ.mdifferentiable (by simp) _)
    ((Q.smooth _ s.property).mdifferentiable (by simp) _)] at hd
  rw [column,map_add,map_smul]
  exact congrArg₂ (· + ·) (congrArg (a • ·) (P.velocity_map Q hψ he s x))
    (DFunLike.congr_fun hd v)

variable [FiniteDimensional ℝ E']
    [∀ s : J, ChartedSpace X (Leaf J u s)] [∀ s : J, IsManifold S ∞ (Leaf J u s)]
    (k : Space I' f J u)

include P Q h k hψ he in
omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem isometry_of_product
    (hc : ∀ r ∈ J.carrier, P.metric r = Q.metric r ∧ ∀ x, P.rate x r = Q.rate x r) :
    inducedField I' I ψ g = f := by
  funext p
  obtain ⟨⟨s,x⟩,rfl⟩ := Q.homeo.surjective p
  ext v w
  obtain ⟨a,V,rfl⟩ := Q.column_surjective k s x v
  obtain ⟨b,W,rfl⟩ := Q.column_surjective k s x w
  have hp := P.column_map Q hψ he s x a V
  have hq := P.column_map Q hψ he s x b W
  change g (ψ (G (s.val,x))) (mfderiv I' I ψ (G (s.val,x)) (Q.column s x a V))
    (mfderiv I' I ψ (G (s.val,x)) (Q.column s x b W)) =
      f (G (s.val,x)) (Q.column s x a V) (Q.column s x b W)
  erw [hp,hq,he,P.product_pair h,Q.product_pair k,(hc _ s.property).1,(hc _ s.property).2]

end Curvature.Temporal.Parametrization
