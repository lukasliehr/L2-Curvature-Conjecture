import Curvature.Registration.EndModel.Zero

/-!
# The label chart over the five-ball

For `st:fd217-1:registration`, translate the given end chart and
restrict its target. The two forms are compared as actual bilinear
maps on the tangent spaces of the original labels.
-/

open Filter Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Harmonic (X)
open SmallGraph (cylinder openCylinder)
open Atlas (coefficients differential)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "S" => 𝓘(ℝ,X)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {y : OpenPartialHomeomorph M X} {q : X} {p : M}

def label (y : OpenPartialHomeomorph M X) (q : X) : OpenPartialHomeomorph M X :=
  ((y.trans (Homeomorph.subRight q).toOpenPartialHomeomorph).symm.restrOpen
    (ball 0 5) isOpen_ball).symm

omit [ChartedSpace X M] [IsManifold S ∞ M] in
theorem label_target (h : ∀ z ∈ ball (0:X) 5, z+q ∈ y.target) :
    (label y q).target = ball (0:X) 5 := by
  apply inter_eq_right.mpr
  exact fun z hz => ⟨trivial,h z hz⟩

omit [ChartedSpace X M] [IsManifold S ∞ M] in
theorem label_centre (hp : p ∈ y.source) : p ∈ (label y (y p)).source := by
  refine ⟨⟨hp,trivial⟩,?_⟩
  change y p - y p ∈ ball (0:X) 5
  simp

theorem label_chart (hy : y ∈ maximalAtlas S ∞ M) (q : X) :
    label y q ∈ maximalAtlas S ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have hs : (label y q).source ⊆ y.source := fun _ hx => hx.1.1
    exact ((contMDiffOn_of_mem_maximalAtlas hy).mono hs).sub_const q
  · have ht : ContMDiff S S ∞ (fun z => z + q) := contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hy).comp ht.contMDiffOn (fun _ hx => hx.1.2)

theorem label_pull (hy : y ∈ maximalAtlas S ∞ M) (hp : p ∈ (label y q).source)
    (F : BilinearField S M) (v w : TangentSpace S p) :
    coefficients y F (label y q p + q)
      (mfderiv S S (label y q) p v) (mfderiv S S (label y q) p w) = F p v w := by
  let χ := label y q
  have he : y ∘ χ.symm =ᶠ[𝓝 (χ p)] (fun z => z+q) := by
    filter_upwards [χ.open_target.eventually_mem (χ.map_source hp)] with z hz
    exact y.right_inv hz.1.2
  have hd : fderiv ℝ (y ∘ χ.symm) (χ p) = ContinuousLinearMap.id ℝ X := by
    rw [he.fderiv_eq]
    exact ((hasFDerivAt_id (𝕜 := ℝ) _).add_const q).fderiv
  have hχ := label_chart hy q
  have h := Atlas.coefficients_transition hχ hp hy hp.1.1 F
    (differential hχ hp v) (differential hχ hp w)
  rw [Atlas.coefficients_apply hχ hp,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply,hd,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply] at h
  rw [show label y q p + q = y p from sub_add_cancel _ _]
  exact h.symm

end

theorem match_of_base {D : MaximalData} {x : D.M} {a B : ℝ} {G : Target → Chart.Form Target}
    {y : OpenPartialHomeomorph D.M X} (H : Cylinder a B G)
    (hy : y ∈ maximalAtlas S ∞ D.M) (hx : x ∈ y.source)
    (ht : ∀ z ∈ ball (0:X) 5, z+y x ∈ y.target)
    (hb : Base G (fun z => coefficients y D.g (z+y x)) (fun z => coefficients y D.k (z+y x))) :
    Match D x a B G (label y (y x)) := by
  let χ := label y (y x)
  have hc := label_chart hy (y x)
  have hn {p : D.M} (hp : p ∈ χ.source) : ‖χ p‖ < 6 :=
    (mem_ball_zero_iff.mp ((label_target ht).le (χ.map_source hp))).trans (by norm_num)
  have hd {p : D.M} (hp : p ∈ χ.source) :
      mfderiv S D₄ (H.reference.zeroLevel ∘ χ) p =
        (mfderiv S D₄ H.reference.zeroLevel (χ p)).comp (mfderiv S S χ p) :=
    mfderiv_comp p ((H.reference.zeroLevel_smooth.contMDiffAt
      (H.reference.zeroDomain_open.mem_nhds (H.zero_mem (hn hp)))).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
  refine ⟨H,hc,label_target ht,label_centre hx,sub_self _,?_,?_⟩
  · intro p hp
    ext v w
    rw [inducedField_apply,hd hp]
    exact (H.first_form hb (hn hp) _ _).trans (label_pull hy hp D.g v w)
  · intro p hp
    ext v w
    rw [inducedField_apply,hd hp]
    exact (H.second_form hb (hn hp) _ _).trans (congrArg Neg.neg (label_pull hy hp D.k v w))

end Curvature.Registration.EndModel
