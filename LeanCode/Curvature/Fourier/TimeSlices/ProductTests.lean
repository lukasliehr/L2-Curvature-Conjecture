import Curvature.Fourier.TimeSlices.Triangle

/-!
# Real tests on products and their slices

For Lemma 4.47 (`st:fourier:weak-slices`), products and sections
remain smooth compact tests. The derivative in the first factor
comes from the ambient ordered derivative in direction (d,0).
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakDeriv testD test_integral_eq)
open Fourier.ProductL2 (slice slice_mem coe_slice)
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Opens A} {V : Opens B}

def rectangle (U : Opens A) (V : Opens B) : Opens (A × B) :=
  ⟨(U : Set A) ×ˢ (V : Set B),U.isOpen.prod V.isOpen⟩

theorem product_support (φ : 𝓓(U,ℝ)) (ψ : 𝓓(V,ℝ)) :
    tsupport (fun z : A × B => φ z.1 * ψ z.2) ⊆ tsupport φ ×ˢ tsupport ψ := by
  refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  have h := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport _ h.1,subset_tsupport _ h.2⟩

def productTest (φ : 𝓓(U,ℝ)) (ψ : 𝓓(V,ℝ)) : 𝓓(rectangle U V,ℝ) :=
  ⟨fun z => φ z.1 * ψ z.2,(φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd),
    (φ.hasCompactSupport.prod ψ.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (product_support φ ψ),
    (product_support φ ψ).trans (Set.prod_mono φ.tsupport_subset ψ.tsupport_subset)⟩

theorem productTest_derivative (φ : 𝓓(U,ℝ)) (ψ : 𝓓(V,ℝ)) (d : A) (z : A × B) :
    testD [(d,0)] (productTest φ ψ) z = testD [d] φ z.1 * ψ z.2 := by
  have ha := ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  have hb := ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  rw [Sobolev.testD_cons,Sobolev.testD_nil,Sobolev.testD_cons,Sobolev.testD_nil]
  change fderiv ℝ ((φ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (d,0) = _
  rw [(ha.mul hb).fderiv]
  simp [mul_comm]

theorem section_support (φ : 𝓓(rectangle U V,ℝ)) (y : B) :
    tsupport (fun x => φ (x,y)) ⊆ Prod.fst '' tsupport φ := by
  refine closure_minimal ?_ (φ.hasCompactSupport.image continuous_fst).isClosed
  intro x hx
  exact ⟨(x,y),subset_tsupport φ hx,rfl⟩

def sectionTest (φ : 𝓓(rectangle U V,ℝ)) (y : B) : 𝓓(U,ℝ) :=
  ⟨fun x => φ (x,y),φ.contDiff.comp (contDiff_id.prodMk contDiff_const),
    (φ.hasCompactSupport.image continuous_fst).of_isClosed_subset
      (isClosed_tsupport _) (section_support φ y),
    (section_support φ y).trans (image_subset_iff.mpr fun _ h => (φ.tsupport_subset h).1)⟩

theorem sectionTest_derivative (φ : 𝓓(rectangle U V,ℝ)) (y : B) (d x : A) :
    testD [d] (sectionTest φ y) x = testD [(d,0)] φ (x,y) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x)
  have he := ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp x hd)
  rw [Sobolev.testD_cons,Sobolev.testD_nil,Sobolev.testD_cons,Sobolev.testD_nil]
  exact DFunLike.congr_fun he.fderiv d

def swapTest (φ : 𝓓(rectangle U V,ℝ)) : 𝓓(rectangle V U,ℝ) := by
  have hs : tsupport (φ ∘ Prod.swap) ⊆ Prod.swap '' tsupport φ := by
    refine closure_minimal ?_ (φ.hasCompactSupport.image continuous_swap).isClosed
    intro z hz
    exact ⟨z.swap,subset_tsupport φ hz,Prod.swap_swap z⟩
  exact ⟨φ ∘ Prod.swap,φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
    (φ.hasCompactSupport.image continuous_swap).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr fun _ h => ⟨(φ.tsupport_subset h).2,(φ.tsupport_subset h).1⟩)⟩

theorem swapTest_derivative (φ : 𝓓(rectangle U V,ℝ)) (d z : B × A) :
    testD [d] (swapTest φ) z = testD [d.swap] φ z.swap := by
  rw [Sobolev.testD_cons,Sobolev.testD_nil,Sobolev.testD_cons,Sobolev.testD_nil]
  have hd := (ContinuousLinearEquiv.prodComm ℝ B A).hasFDerivAt (x := z)
  exact DFunLike.congr_fun (((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z hd).fderiv) d

end Curvature.Fourier.TimeSlices
