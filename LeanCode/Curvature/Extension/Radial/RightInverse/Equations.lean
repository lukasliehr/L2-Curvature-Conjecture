import Curvature.Extension.Radial.RightInverse.Matrix
import Curvature.Extension.Radial.RightInverse.Testing
import Curvature.Extension.Classical.Residual.Linear

/-!
# The two weak equations for a single cone

The adjoint identities turn the kernel tests into weak equations for
the matrix convolutions. Separation uses real scalar tests in each
coordinate of the momentum equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Radial
open Weighted Classical

private theorem eq_of_tests {f g : X → ℝ}
    (hf : LocallyIntegrableOn f univ volume) (hg : LocallyIntegrableOn g univ volume)
    (h : ∀ φ : 𝓓((⊤ : Region), ℝ), (∫ x, φ x * f x) = ∫ x, φ x * g x) :
    f =ᵐ[vol ⊤] g := by
  have he : Sobolev.HasWeakDeriv volume ⊤ [] f g := by
    refine ⟨hf, hg, fun φ => ?_⟩
    simpa only [smul_eq_mul, List.length_nil, pow_zero, one_mul, Sobolev.testD_nil] using
      (h φ).symm
  exact (Sobolev.weakDeriv_nil_iff.mp he).2

private theorem entry_local {s : ℕ} {ν : ℝ} (u : Ordered Sym s ν) (i j : Spatial) :
    LocalSobolev ⊤ s (fun x => matrixField u.repr x i j) :=
  (u.mem.map (entry i j)).1

private def vectorTests (j : Spatial) (φ : 𝓓((⊤ : Region), ℝ)) :
    Spatial → 𝓓((⊤ : Region), ℝ) :=
  fun i => if j = i then φ else 0

private theorem vectorTests_apply (j : Spatial) (φ : 𝓓((⊤ : Region), ℝ)) (x : X) :
    testVector (vectorTests j φ) x = EuclideanSpace.single j (φ x) := by
  ext i
  by_cases hi : j = i
  · subst i
    simp [testVector, vectorTests]
  · simp [testVector, vectorTests, hi, Ne.symm hi]

private theorem vectorTests_smooth (j : Spatial) (φ : 𝓓((⊤ : Region), ℝ)) :
    ContDiff ℝ ∞ (testVector (vectorTests j φ)) ∧ HasCompactSupport (testVector (vectorTests j φ)) := by
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ (basisVector j)
  have he : testVector (vectorTests j φ) = L ∘ φ := by
    funext x
    rw [vectorTests_apply]
    change EuclideanSpace.single j (φ x) = φ x • EuclideanSpace.single j (1 : ℝ)
    ext i
    simp
  rw [he]
  exact ⟨L.contDiff.comp φ.contDiff, φ.hasCompactSupport.comp_left (map_zero L)⟩

namespace ScalarBound

theorem scalar_inverse (H : ScalarBound) (a : Dir) (u : Z ℝ) :
    Residual.scalarLinear (H.scalarMatrix a u) = u := by
  apply Space.ext
  apply eq_of_tests (Residual.scalarLinear _).mem.1.localL2.locallyIntegrable
    u.mem.1.localL2.locallyIntegrable
  intro φ
  have h := K₂_weighted_test a (zMem u) (H.scalarMatrix_repr a u) φ.contDiff φ.hasCompactSupport
  refine Eq.trans ?_ ((L_adjoint (entry_local _) φ).eq.trans h.eq)
  apply integral_congr_ae
  filter_upwards [Residual.scalarLinear_repr (H.scalarMatrix a u)] with x hx
  rw [hx]

theorem vector_inverse (H : ScalarBound) (a : Dir) (u : Z X) :
    Residual.momentumLinear (H.vectorMatrix a u) = u := by
  let U := H.vectorMatrix a u
  have hi (j : Spatial) :
      (fun x => (Residual.momentumLinear U).repr x j) =ᵐ[vol ⊤] fun x => u.repr x j := by
    apply eq_of_tests ((Residual.momentumLinear U).mem.map
      (EuclideanSpace.proj j : X →L[ℝ] ℝ)).1.localL2.locallyIntegrable
      (u.mem.map (EuclideanSpace.proj j : X →L[ℝ] ℝ)).1.localL2.locallyIntegrable
    intro φ
    obtain ⟨hd, hc⟩ := vectorTests_smooth j φ
    have hs : ∀ᵐ x ∂volume, (matrixField U.repr x).IsSymm :=
      .of_forall fun x => (mem_Sym _).mp (U.repr x).property
    have h := K₁_weighted_test a (zMem u) (H.vectorMatrix_repr a u) hd hc
    have h' := D_adjoint (entry_local U) hs (H.vectorMatrix_trace a u) (vectorTests j φ)
    refine Eq.trans ?_ ((h'.eq.trans h.eq).trans ?_)
    · apply integral_congr_ae
      filter_upwards [Residual.momentumLinear_repr U] with x hx
      rw [hx]
      rw [Finset.sum_eq_single j]
      · simp [vectorTests]
      · intro i _ hi
        simp [vectorTests, Ne.symm hi]
      · simp
    · apply integral_congr_ae
      filter_upwards with x
      simp [vectorTests_apply, EuclideanSpace.inner_single_left, mul_comm]
  apply Space.ext
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext fun i => hx i

end ScalarBound
end Curvature.Extension.Radial
