import Curvature.Optical.Massive.EnergySpace.Bridge.Test
import Curvature.Optical.Massive.EnergySpace.Metric

/-!
# Weighted tests in Cartesian directions

The matrix taking the adjoint of the orthonormal direction list
also absorbs the area density. Its inverse, using the dual frame,
realizes every compact smooth list on the open slab.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Bridge

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M) {r : ℕ}

local notation "V" => ListSpace r
local notation "W" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev Test (s : ℝ) (r : ℕ) := 𝓓(openSlab s,Gradient 2 (ListSpace r))

def push (Z : Test s r) (i : Fin 2) (z : Base) :=
  ∑ b, (D.J z * D.e z.1 z.2 b i) • Z z b

theorem push_test (Z : Test s r) (i : Fin 2) :
    ∃ φ : 𝓓(openSlab s,V), EqOn φ (push D Z i) (openSlab s) := by
  refine (Sobolev.test_zero_extension ?_ Z.hasCompactSupport Z.tsupport_subset ?_).exists
  · exact ContDiffOn.sum fun b _ =>
      ((D.J_smooth.mono Planar.open_subset).mul ((contDiffOn_piLp 2).mp
        ((D.parallel.smooth b).mono Planar.open_subset) i)).smul
          ((contDiff_piLp 2).mp Z.contDiff b).contDiffOn
  intro z _ hz
  simp [push,image_eq_zero_of_notMem_tsupport hz]

def tests (Z : Test s r) : Tests s r := fun i => (push_test D Z i).choose

theorem tests_eq (Z : Test s r) (i : Fin 2) {z : Base} (hz : z ∈ (openSlab s : Set Base)) :
    tests D Z i z = push D Z i z := (push_test D Z i).choose_spec hz

def pull (T : Tests s r) (z : Base) : W :=
  WithLp.toLp 2 fun b => ∑ i, ((D.J z)⁻¹ * D.γ z (axis i) (D.e z.1 z.2 b)) • T i z

theorem pull_test (T : Tests s r) :
    ∃ Z : Test s r, EqOn Z (pull D T) (openSlab s) := by
  let K := ⋃ i, tsupport (T i)
  have hk : IsCompact K := isCompact_iUnion fun i => (T i).hasCompactSupport
  refine (Sobolev.test_zero_extension ?_ hk (iUnion_subset fun i => (T i).tsupport_subset) ?_).exists
  · refine (contDiffOn_piLp 2).mpr fun b => ?_
    simp only [pull,WithLp.ofLp_toLp]
    refine ContDiffOn.sum fun i _ => ?_
    have hj := D.J_smooth.inv fun _ hz => (D.J_pos hz).ne'
    have hm := (D.γ_smooth.clm_apply (contDiffOn_const (c := axis i))).clm_apply
      (D.parallel.smooth b)
    exact ((hj.mul hm).mono Planar.open_subset).smul (T i).contDiff.contDiffOn
  intro z _ hz
  have he (i) : T i z = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
  apply PiLp.ext
  intro b
  simp [pull,he]

theorem dual {z : Base} (hz : z ∈ Strip s) (i j : Fin 2) :
    (∑ b, D.e z.1 z.2 b i * D.γ z (axis j) (D.e z.1 z.2 b)) = axis j i := by
  have ho : Observer.OrthoFrame (D.γ z).toBilinForm (D.e z.1 z.2) := D.parallel.ortho _ hz.1 _
  have he (b) : D.γ z (axis j) (D.e z.1 z.2 b) = (D.e z.1 z.2).repr (axis j) b :=
    ho.coord _ _
  conv_rhs => rw [← (D.e z.1 z.2).sum_repr (axis j)]
  have h (f : Fin 2 → X) : (∑ j, f j) i = ∑ j, f j i :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f Finset.univ
  rw [h]
  simp only [he,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem surjective (T : Tests s r) : ∃ Z : Test s r, tests D Z = T := by
  obtain ⟨Z,hZ⟩ := pull_test D T
  refine ⟨Z,funext fun i => ?_⟩
  ext z : 1
  by_cases hz : z ∈ (openSlab s : Set Base)
  · rw [tests_eq D Z i hz,push,hZ hz]
    have hj := (D.J_pos (Planar.open_subset hz)).ne'
    simp only [pull,WithLp.ofLp_toLp,Finset.smul_sum,← mul_smul]
    rw [Finset.sum_comm]
    have he (j b : Fin 2) : D.J z * D.e z.1 z.2 b i *
        ((D.J z)⁻¹ * D.γ z (axis j) (D.e z.1 z.2 b)) =
        D.e z.1 z.2 b i * D.γ z (axis j) (D.e z.1 z.2 b) := by field_simp
    simp only [he,← Finset.sum_smul,dual D (Planar.open_subset hz)]
    simp [axis]
  rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (tests D Z i) from
    fun h => hz ((tests D Z i).tsupport_subset h)),
    image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (T i) from
    fun h => hz ((T i).tsupport_subset h))]

theorem principal (Z : Test s r) {z : Base} (hz : z ∈ (openSlab s : Set Base))
    (w : W) :
    D.J z • ⟪Z z,(WithLp.toLp 2 (fun i => eval w (D.e z.1 z.2 i)) : W)⟫_ℝ =
      ∑ a, ⟪tests D Z a z,w a⟫_ℝ := by
  have he (b : Fin 2) : eval w (D.e z.1 z.2 b) = ∑ a, D.e z.1 z.2 b a • w a := rfl
  rw [PiLp.inner_apply,Finset.smul_sum]
  simp only [he,inner_sum,real_inner_smul_right,smul_eq_mul,
    Finset.mul_sum,tests_eq D Z _ hz,push,sum_inner,real_inner_smul_left,mul_assoc]
  exact Finset.sum_comm

end Curvature.Optical.Massive.EnergySpace.Bridge
