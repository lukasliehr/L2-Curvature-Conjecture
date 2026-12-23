import Curvature.Bel.BoundaryAlgebra.Gram
import Curvature.Optical.MassiveShear.AngularGradient.Velocity

/-!
# The area form of the screen in the frame of a cut

For `st:fd116-2:angular-gradient`. The values of the positive area form on a parallel orthonormal
frame are continuous along a cut and have absolute value one or zero. Since the plane is connected
they are constant. So the one-form `Ξ` has the components `(3/2)(ρm_i + ς ∑ m_b ε_ib)` with constant
numbers `ε_ib`.
-/

open Filter Matrix Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open NormalFoliation.OrientedVolume (timeFirst)
open Sharp (X)
open Slab (side)

section Fields

variable {S : ℝ} (G : Geometry S)

theorem Geometry.observer_smooth : ContDiffOn ℝ ∞ G.slab.T (side (Icc 0 S) Space) := by
  have h := G.slab.smooth_T (chartAt Space (0 : Space)) (chart_mem_maximalAtlas 0)
  rw [rep_space] at h
  exact h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩

theorem Geometry.unitNormal_smooth (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun p => G.phase.N p θ) (side (Icc 0 S) Space) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h := (comp_N (P := G.phase) (chart_mem_maximalAtlas θ) (preferred_angle hθ)).regular
    (preferred_angle hθ) (chartAt Space (0 : Space)) (chart_mem_maximalAtlas 0)
  rw [rep_space] at h
  exact h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩

end Fields

/-- The determinant of four continuous vector fields is continuous. -/
theorem det_continuous (b : Basis Slot ℝ (ℝ × Space)) {v : X → Slot → ℝ × Space}
    (hv : ∀ i, Continuous fun y => v y i) : Continuous fun y => b.det (v y) := by
  simp only [Basis.det_apply,Matrix.det_apply,Basis.toMatrix_apply]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul
    (continuous_finsetProd _ fun i _ => ?_) _
  exact (b.coord (σ i)).toContinuousLinearMap.continuous.comp (hv i)

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)

/-- The positive area form of the screen on two vectors of the frame of a cut. -/
def areaSign (a b : Fin 2) (y : X) : ℝ :=
  G.slab.volume G.o (C.Φ y) ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y a,C.E y b]

theorem areaSign_continuous (a b : Fin 2) : Continuous (C.areaSign a b) := by
  have hm : MapsTo C.Φ univ (side (Icc 0 S) Space) := fun _ _ => ⟨C.time,mem_univ _⟩
  have hT : Continuous fun y => G.slab.T (C.Φ y) := (contDiffOn_univ.mp
    (G.observer_smooth.comp C.Φ_smooth.contDiffOn hm)).continuous
  have hN : Continuous fun y => G.phase.N (C.Φ y) θ := (contDiffOn_univ.mp
    ((G.unitNormal_smooth θ).comp C.Φ_smooth.contDiffOn hm)).continuous
  let w (y : X) : Slot → ℝ × Space :=
    ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y a,C.E y b]
  have hw (i : Slot) : Continuous fun y => w y i := by
    fin_cases i
    · exact hT
    · exact hN
    · exact (C.E_smooth a).continuous
    · exact (C.E_smooth b).continuous
  have hd : Continuous fun y =>
      G.slab.density G.o.basis (chartAt Space (0 : Space)) (C.Φ y) :=
    (smooth_density G.o.basis (chart_mem_maximalAtlas 0)).continuousOn.comp_continuous
      C.Φ_smooth.continuous fun y => ⟨⟨C.time,mem_univ _⟩,mem_univ _,mem_univ _⟩
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨s,hs⟩ := volume_near G.o (χ := chartAt Space (0 : Space)) (chart_mem_maximalAtlas 0)
    (p := C.Φ y₀) C.time (mem_univ _)
  have h₁ : Tendsto C.Φ (𝓝 y₀)
      (𝓝[(Curvature.Time.Domain.closedInterval G.pos).carrier ×ˢ univ] (C.Φ y₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨C.Φ_smooth.continuous.continuousAt,
      .of_forall fun y => ⟨C.time,mem_univ _⟩⟩
  have h₂ : ∀ᶠ y in 𝓝 y₀, C.areaSign a b y =
      s * (G.slab.density G.o.basis (chartAt Space (0 : Space)) (C.Φ y) *
        (timeFirst G.o.basis).det (w y)) := by
    filter_upwards [h₁.eventually hs] with y hy
    refine (hy _).trans ?_
    rw [frame_space]
    rfl
  exact ((continuous_const.mul (hd.mul (det_continuous _ hw))).continuousAt (x := y₀)).congr
    (h₂.mono fun _ h => h.symm)

theorem areaSign_self (a : Fin 2) (y : X) : C.areaSign a a y = 0 :=
  AlternatingMap.map_eq_zero_of_eq _ _ (i := (2 : Slot)) (j := (3 : Slot)) rfl (by decide)

theorem areaSign_sq {a b : Fin 2} (hab : a ≠ b) (y : X) : C.areaSign a b y ^ 2 = 1 := by
  have hp : (C.Φ y).1 ∈ Icc 0 S := C.time
  have hl := G.phase.laws (p := C.Φ y) hp (mem_univ θ)
  have e₁ : G.slab.metric (C.Φ y) (G.slab.T (C.Φ y)) (G.slab.T (C.Φ y)) = -1 := hl.TT
  have e₂ : G.slab.metric (C.Φ y) (G.phase.N (C.Φ y) θ) (G.phase.N (C.Φ y) θ) = 1 := hl.NN
  have e₃ : G.slab.metric (C.Φ y) (G.slab.T (C.Φ y)) (G.phase.N (C.Φ y) θ) = 0 := hl.TN
  have e₄ : G.slab.metric (C.Φ y) (G.phase.N (C.Φ y) θ) (G.slab.T (C.Φ y)) = 0 := hl.NT
  have f₁ (c : Fin 2) : G.slab.metric (C.Φ y) (G.slab.T (C.Φ y)) (C.E y c) = 0 :=
    ((C.screenPair y).mem c).1
  have f₂ (c : Fin 2) : G.slab.metric (C.Φ y) (G.phase.N (C.Φ y) θ) (C.E y c) = 0 :=
    ((C.screenPair y).mem c).2
  have f₃ (c : Fin 2) : G.slab.metric (C.Φ y) (C.E y c) (G.slab.T (C.Φ y)) = 0 :=
    (hl.symm _ _).trans (f₁ c)
  have f₄ (c : Fin 2) : G.slab.metric (C.Φ y) (C.E y c) (G.phase.N (C.Φ y) θ) = 0 :=
    (hl.symm _ _).trans (f₂ c)
  have g₁ (c d : Fin 2) : G.slab.metric (C.Φ y) (C.E y c) (C.E y d) = if c = d then 1 else 0 :=
    (C.screenPair y).pair c d
  have hd : finrank ℝ (ℝ × Space) = 4 := by simp
  let u : Slot → ℝ × Space := ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y a,C.E y b]
  have h₁ : (Matrix.of fun i j => G.slab.flat (C.Φ y) (u i) (u j)) =
      Matrix.diagonal ![-1,1,1,1] := by
    ext i j
    change G.slab.flat (C.Φ y) (u i) (u j) = _
    rw [flat_apply hp]
    fin_cases i <;> fin_cases j <;>
      simp [u,e₁,e₂,e₃,e₄,f₁,f₂,f₃,f₄,g₁,hab,hab.symm,Matrix.diagonal]
  have h₂ : |C.areaSign a b y| = 1 := by
    refine (Bel.BoundaryAlgebra.volume_gram_dim (G.slab.flat (C.Φ y)) (G.o.fibre (C.Φ y)) hd
      u).trans ?_
    rw [h₁,Matrix.det_diagonal,Fin.prod_univ_four]
    simp
  rw [← sq_abs,h₂,one_pow]

/-- The area form of the screen is constant in the parallel frame along a cut. -/
theorem areaSign_constant (a b : Fin 2) : ∃ s : ℝ, |s| ≤ 1 ∧ ∀ y, C.areaSign a b y = s := by
  obtain rfl | hab := eq_or_ne a b
  · exact ⟨0,by simp,C.areaSign_self a⟩
  · obtain h | h := isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
      (C.areaSign_continuous a b).continuousOn fun y _ => C.areaSign_sq hab y
    · exact ⟨1,by simp,fun y => h (mem_univ y)⟩
    · exact ⟨-1,by simp,fun y => h (mem_univ y)⟩

variable (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X)

/-- The rotated one-form of the angular velocity in the frame of a cut. -/
theorem rotated_entry (i : Fin 2) : G.phase.rotated G.o (C.Φ y) θ (G.phase.W (C.Φ y) θ ν)
    (C.E y i) = ∑ b, C.velocity ν b y * C.areaSign i b y := by
  rw [rotated_apply]
  let F := G.slab.volume G.o (C.Φ y)
  let g : (ℝ × Space) →ₗ[ℝ] ℝ := F.toMultilinearMap.toLinearMap
    ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y i,0] (3 : Slot)
  have hg (Y : ℝ × Space) :
      F ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y i,Y] = g Y := by
    change _ = F (Function.update ![G.slab.T (C.Φ y),G.phase.N (C.Φ y) θ,C.E y i,0] (3 : Slot) Y)
    congr 1
    funext i
    fin_cases i <;> rfl
  refine (hg _).trans ?_
  rw [C.velocity_expand ν y,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,smul_eq_mul,← hg]
  rfl

/-- The components of the one-form `Ξ`. -/
theorem curvatureXi_entry (i : Fin 2) : G.curvatureXi (C.Φ y) θ ν (C.E y i) =
    3/2 * (C.velocity ν i y * G.phase.rho (C.Φ y) θ +
      ∑ b, C.velocity ν b y * (C.areaSign i b y * G.phase.sigma G.o (C.Φ y) θ)) := by
  have h : G.curvatureXi (C.Φ y) θ ν (C.E y i) = 3/2 * (G.phase.rho (C.Φ y) θ * C.velocity ν i y +
      G.phase.sigma G.o (C.Φ y) θ * G.phase.rotated G.o (C.Φ y) θ (G.phase.W (C.Φ y) θ ν)
        (C.E y i)) := rfl
  rw [h,C.rotated_entry,Finset.mul_sum,mul_comm (G.phase.rho _ _)]
  refine congrArg (fun z => 3/2 * (_ + z)) (Finset.sum_congr rfl fun b _ => ?_)
  ring

end Sheet

end Curvature.Optical.MassiveShear
