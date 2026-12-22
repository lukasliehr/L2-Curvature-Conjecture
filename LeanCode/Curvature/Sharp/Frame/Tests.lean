import Curvature.Sharp.Frame.Space
import Mathlib.Analysis.Distribution.TestFunction

/-!
# The dense real test graph

The two labels of a test are its frame list and its covariant
gradient. A real section of the complexified list bundle is a
real list at every point, including outside its compact support.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open scoped Distributions

abbrev Test (r : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens X), ListSpace r)

theorem pure_smooth (f : X → ListSpace r) :
    (L.bundle r).SmoothOn (L.pureSection f) univ ↔ ContDiff ℝ ∞ f := by
  rw [Heat.Plane.BundleData.SmoothOn,pureSection,Heat.Plane.BundleData.re_complex,
    Heat.Plane.BundleData.im_complex]
  have hz : (L.bundle r).RealSmooth 0 univ := contMDiffOn_zeroSection ℝ _
  rw [and_iff_left hz,Heat.Plane.BundleData.RealSmooth,contMDiffOn_univ,contDiff_iff_contDiffAt]
  exact forall_congr' fun _ => regular_iff

theorem pure_support (f : X → ListSpace r) :
    Heat.Plane.Supported (L.pureSection f) ↔ HasCompactSupport f := by
  constructor
  · rintro ⟨A,hA,h⟩
    refine HasCompactSupport.intro hA fun x hx => ?_
    have he := (L.pureSection_apply f x).symm.trans (h x hx)
    exact embed.injective (he.trans (map_zero embed).symm)
  · intro h
    exact ⟨tsupport f,h,fun x hx => by
      rw [L.pureSection_apply,image_eq_zero_of_notMem_tsupport hx,map_zero]
      rfl⟩

def test (f : Test r) : (L.bundle r).tests :=
  ⟨L.pureSection f,(L.pure_smooth _).mpr f.contDiff,(L.pure_support _).mpr f.hasCompactSupport⟩

theorem test_real (f : Test r) : (L.bundle r).im (L.test f).val = 0 :=
  (L.bundle r).im_complex _ _

theorem real_test (z : (L.bundle r).tests) (hz : (L.bundle r).im z.val = 0) :
    ∃ f : Test r, L.test f = z := by
  let f : X → ListSpace r := (L.bundle r).re z.val
  have he : L.pureSection f = z.val := by
    refine Eq.trans ?_ ((L.bundle r).complex_re_im z.val)
    rw [hz]
    rfl
  have hf := (L.pure_smooth f).mp (he.symm ▸ z.property.1)
  have hk := (L.pure_support f).mp (he.symm ▸ z.property.2)
  exact ⟨⟨f,hf,hk,Set.subset_univ _⟩,Subtype.ext he⟩

def lift (f : Test r) : L.Space r :=
  ⟨((L.bundle r).testGraph L.P).lift (L.test f),
    (((L.bundle r).reflectionData L.P).lift (L.test f)).trans
      (congrArg ((L.bundle r).testGraph L.P).lift
        (((L.bundle r).reflectTest_fixed _).mpr (L.test_real f)))⟩

theorem lift_ae (f : Test r) : ⇑(L.include₁ r (L.lift f)) =ᵐ[L.P.μ] f := by
  have he := L.complexClass_ae (L.include₁ r (L.lift f))
  rw [L.include₁_value] at he
  filter_upwards [he,(L.bundle r).testClassLp_ae L.P 2 (L.test f)] with x hx h
  have hu := ((L.bundle r).iso x).injective (hx.symm.trans h)
  exact (embed (E := ListSpace r)).injective (hu.trans (L.pureSection_apply f x))

theorem read_lift (f : Test r) :
    ⇑(L.read r (L.include₁ r (L.lift f))) =ᵐ[volume] f :=
  (L.read_ae r _).trans (L.P.ae_iff.mp (L.lift_ae f))

theorem lift_sub (f g : Test r) : L.lift (f-g) = L.lift f - L.lift g := by
  apply L.include₁_injective r
  rw [map_sub]
  apply Lp.ext
  exact (L.lift_ae (f-g)).trans (((L.lift_ae f).sub (L.lift_ae g)).symm.trans
    (Lp.coeFn_sub _ _).symm)

theorem approximate (u : L.Space r) :
    ∃ f : ℕ → Test r, Tendsto (fun n => L.lift (f n)) atTop (𝓝 u) := by
  obtain ⟨z,hz,ht⟩ := (L.bundle r).real_tests_dense L.P u
  choose f he using fun n => L.real_test (z n) (hz n)
  refine ⟨f,tendsto_subtype_rng.mpr ?_⟩
  exact ht.congr (fun n => congrArg ((L.bundle r).testGraph L.P).lift (he n).symm)

theorem derivative_test (f : Test r) (x : X) (i : Fin 2) :
    (L.bundle r).cov (L.test f).val x i = embed (L.derivative f x (axis i)) := by
  change (L.bundle r).cov ((L.bundle r).complex f 0) x i = _
  rw [Heat.Plane.BundleData.cov,Heat.Plane.BundleData.along,
    Heat.Plane.BundleData.re_complex,Heat.Plane.BundleData.im_complex,(L.bundle r).D.zero]
  change ofPair (L.derivative f x (axis i)) 0 = _
  simp [Complexified.ofPair]

end Leaf
end Curvature.Sharp.Frame
