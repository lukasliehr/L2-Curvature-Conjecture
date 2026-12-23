import Curvature.Coulomb.Data.Coordinate
import Curvature.Coulomb.Data.Window
import Curvature.Coulomb.Window.BoundedDerivatives

/-!
# Clause (2) and the singleton window

Completion of `st:fm043-1:window-data`. For `a < b` the paths in `C_b^r` express that all
coordinate time and space derivatives of `g, g⁻¹, n, n⁻¹` are bounded. On a singleton the
conditions are bounded spatial derivatives and `D_x g, Γ ∈ Hᵐ`. The constant family with lapse
one is a smooth extension through the time of the slice and a window with the same constants.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Chart (Form)
open CoordinateDensity (matrix matrix_apply)
open Sobolev (axis classicalGradient MultiIndex)
open Mixed (derivs)
open Connection.Buffer (H)
open Window (BoundedPath SobolevPath boundedPath_singleton sobolevPath_singleton mixed
  bounded_derivatives_iff path_const derivs_const)

local notation "I" => 𝓘(ℝ, X)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c d t C_S K C_A : ℝ}

/-- Matrix inversion is smooth at an invertible matrix. -/
theorem inverse_smooth {A : Mat₃} (h : A.det ≠ 0) : ContDiffAt ℝ ∞ (fun B : Mat₃ => B⁻¹) A := by
  have ha := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ ha.unit

theorem matrix_smoothOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → Mat₃}
    {s : Set P} (h : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) s) : ContDiffOn ℝ ∞ G s := by
  have he : G = fun y => ∑ i, ∑ j, G y i j • Matrix.single i j (1:ℝ) := by
    funext y
    conv_lhs => rw [Matrix.matrix_eq_sum_single (G y)]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul contDiffOn_const

theorem familySmooth_constant {f : X → F} (hf : ContDiff ℝ ∞ f) (c d : ℝ) :
    FamilySmooth c d fun z => f z.2 := by
  by_cases h : c = d
  · rw [FamilySmooth,if_pos h]
    exact hf
  · rw [FamilySmooth,if_neg h]
    exact fun z _ => Slab.germ_iff.mpr ⟨univ,fun z => f z.2,isOpen_univ,mem_univ z,
      (hf.comp contDiff_snd).contDiffOn,fun _ _ => rfl⟩

namespace FrameFamily

variable (W : FrameFamily a b)

theorem array_apply (t : ℝ) (x : X) (i j : Fin 3) :
    W.array t x i j = W.h (t,x) (axis i) (axis j) := matrix_apply _ _ _ _

theorem det_ne (ht : t ∈ Icc a b) (x : X) : (W.array t x).det ≠ 0 :=
  (gram_det_positive (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (W.h (t,x)).toBilinForm
    (W.symm t ht x) (W.pos t ht x)).ne'

theorem array_smooth (hab : a < b) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => W.array z.1 z.2) (Icc a b ×ˢ univ) :=
  matrix_smoothOn fun i j => (((((familySmooth_iff hab).mp W.smooth_h).smooth.clm_apply
    (contDiffOn_const (c := axis i))).clm_apply (contDiffOn_const (c := axis j))).congr
      fun z _ => W.array_apply z.1 z.2 i j)

theorem array_inverse_smooth (hab : a < b) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => (W.array z.1 z.2)⁻¹) (Icc a b ×ˢ univ) := fun z hz =>
  (inverse_smooth (W.det_ne hz.1 z.2)).comp_contDiffWithinAt z (W.array_smooth hab z hz)

/-- For `a < b` the paths in the spaces `C_b^r` express that all coordinate space and time
derivatives, including order zero, of `g, g⁻¹, n, n⁻¹` are bounded on `[a,b] × ℝ³`. -/
theorem bounded_iff (hab : a < b) :
    ((∀ r, BoundedPath a b ⊤ r W.array) ↔ ∀ q α, ∃ C, ∀ t ∈ Icc a b, ∀ x : X,
      ‖mixed a b (fun z => W.array z.1 z.2) q α (t,x)‖ ≤ C) ∧
    ((∀ r, BoundedPath a b ⊤ r fun t x => (W.array t x)⁻¹) ↔ ∀ q α, ∃ C, ∀ t ∈ Icc a b, ∀ x : X,
      ‖mixed a b (fun z => (W.array z.1 z.2)⁻¹) q α (t,x)‖ ≤ C) ∧
    ((∀ r, BoundedPath a b ⊤ r fun t x => W.n (t,x)) ↔ ∀ q α, ∃ C, ∀ t ∈ Icc a b, ∀ x : X,
      ‖mixed a b W.n q α (t,x)‖ ≤ C) ∧
    ((∀ r, BoundedPath a b ⊤ r fun t x => (W.n (t,x))⁻¹) ↔ ∀ q α, ∃ C, ∀ t ∈ Icc a b, ∀ x : X,
      ‖mixed a b (fun z => (W.n z)⁻¹) q α (t,x)‖ ≤ C) := by
  have hn := (W.smooth_n hab).smooth
  exact ⟨bounded_derivatives_iff hab (W.array_smooth hab),
    bounded_derivatives_iff hab (W.array_inverse_smooth hab),bounded_derivatives_iff hab hn,
    bounded_derivatives_iff hab (hn.inv fun z hz => (W.lapse hab z.1 hz.1 z.2).1.ne')⟩

end FrameFamily

theorem bounded_singleton {f : ℝ → X → F} (hf : ContDiff ℝ ∞ (f a)) :
    (∀ r, BoundedPath a a ⊤ r f) ↔ ∀ α : MultiIndex 3, ∃ C, ∀ x, ‖derivs axis α (f a) x‖ ≤ C := by
  constructor
  · intro h α
    exact (boundedPath_singleton.mp (h (Weighted.degree α))).2 ⟨α,Weighted.mem_indices.mpr le_rfl⟩
  · exact fun h r => boundedPath_singleton.mpr
      ⟨hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r),fun α => h α.val⟩

/-- On a singleton the conditions are bounded spatial derivatives of every order of `g(a)` and
`g(a)⁻¹`, and `D_x g(a), Γ(a) ∈ Hᵐ(dx)` for every m. -/
theorem FrameFamily.singleton_iff (W : FrameFamily a a) :
    ((∀ r, BoundedPath a a ⊤ r W.array) ↔
      ∀ α : MultiIndex 3, ∃ C, ∀ x, ‖derivs axis α (W.array a) x‖ ≤ C) ∧
    ((∀ r, BoundedPath a a ⊤ r fun t x => (W.array t x)⁻¹) ↔
      ∀ α : MultiIndex 3, ∃ C, ∀ x, ‖derivs axis α (fun x => (W.array a x)⁻¹) x‖ ≤ C) ∧
    ((∀ m, SobolevPath a a ⊤ m fun t => classicalGradient (W.array t)) ↔
      ∀ m, ∃ u : H m (Sobolev.Gradient 3 Mat₃), H.value m u =ᵐ[volume]
        classicalGradient (W.array a)) ∧
    ((∀ m, SobolevPath a a ⊤ m fun t => components (W.connection t)) ↔
      ∀ m, ∃ u : H m (Sobolev.Gradient 3 Mat₃), H.value m u =ᵐ[volume]
        components (W.connection a)) := by
  have ha : a ∈ Icc a a := left_mem_Icc.mpr le_rfl
  have hs : ContDiff ℝ ∞ (W.array a) := smooth_matrix.mpr fun i j => by
    have h := (((W.smooth_h.slice W.le ha).clm_apply (contDiff_const (c := axis i))).clm_apply
      (contDiff_const (c := axis j)))
    rwa [show (fun x : X => W.h (a,x) (axis i) (axis j)) = fun x => W.array a x i j from
      funext fun x => (W.array_apply a x i j).symm] at h
  refine ⟨bounded_singleton hs,bounded_singleton (f := fun t x => (W.array t x)⁻¹) ?_,
    forall_congr' fun m => sobolevPath_singleton,forall_congr' fun m => sobolevPath_singleton⟩
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (inverse_smooth (W.det_ne ha x)).comp x hs.contDiffAt

namespace WindowData

variable (W : WindowData a a C_S K C_A)

/-- The constant extension of a singleton window, with lapse one. -/
def constant (hcd : c ≤ d) : WindowData c d C_S K C_A :=
  have ha : a ∈ Icc a a := left_mem_Icc.mpr le_rfl
  let V : FrameFamily c d :=
    { n := fun _ => 1
      h := fun z => W.h (a,z.2)
      E := fun j z => W.E j (a,z.2)
      le := hcd
      smooth_h := familySmooth_constant (W.smooth_h.slice W.le ha) c d
      smooth_E := fun j => familySmooth_constant ((W.smooth_E j).slice W.le ha) c d
      symm := fun _ _ => W.symm a ha
      pos := fun _ _ => W.pos a ha
      ortho := fun _ _ => W.ortho a ha
      smooth_n := fun h => (familySmooth_iff h).mp (familySmooth_constant contDiff_const c d)
      lapse := fun _ _ _ _ => ⟨one_pos,le_rfl⟩ }
  have hG (t) (ht : t ∈ Icc c d) : V.connection t = W.connection a := by
    rw [V.connection_eq ht,W.connection_eq ha]
    rfl
  have hB {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ} {f : X → Y}
      (h : BoundedPath a a ⊤ r fun _ => f) : BoundedPath c d ⊤ r fun _ => f := by
    obtain ⟨G,-,hG⟩ := h
    exact ⟨fun _ => G a,path_const _ _ _,fun _ _ => hG a ha⟩
  have hO {f : X → ℝ} (hf : f = fun _ => 1) (r : ℕ) : BoundedPath c d ⊤ r fun _ => f := by
    refine hB ((bounded_singleton (f := fun _ => f) (hf ▸ contDiff_const)).mpr ?_ r)
    intro α
    obtain ⟨c',h⟩ := derivs_const α (1:ℝ)
    exact ⟨‖c'‖,fun x => (congrArg norm (hf ▸ congrFun h x)).le⟩
  { V with
    one_le_S := W.one_le_S
    one_le_K := W.one_le_K
    one_le_A := W.one_le_A
    comparable := by
      obtain ⟨Λ,hΛ,h⟩ := W.comparable
      exact ⟨Λ,hΛ,fun _ _ => h a ha⟩
    sobolev := fun _ _ => W.sobolev a ha
    ricci := fun _ _ => W.ricci a ha
    exhausted := fun _ _ => W.exhausted a ha
    bounded_metric := fun r => by
      obtain ⟨G,-,h⟩ := W.bounded_metric r
      exact ⟨fun _ => G a,path_const _ _ _,fun _ _ => h a ha⟩
    bounded_inverse := fun r => by
      obtain ⟨G,-,h⟩ := W.bounded_inverse r
      exact ⟨fun _ => G a,path_const _ _ _,fun _ _ => h a ha⟩
    bounded_lapse := fun _ => hO rfl
    bounded_reciprocal := fun _ => hO (funext fun _ => inv_one)
    gradient_path := fun m => by
      obtain ⟨G,-,h⟩ := W.gradient_path m
      exact ⟨fun _ => G a,path_const _ _ _,fun _ _ => h a ha⟩
    connection_path := fun m => by
      obtain ⟨G,-,h⟩ := W.connection_path m
      exact ⟨fun _ => G a,path_const _ _ _,fun t ht => (h a ha).trans
        (.of_eq (congrArg components (hG t ht).symm))⟩ }

/-- The extension has the given metric and frame at every time. In particular a singleton window
has smooth extensions through its time. -/
theorem constant_slice (hcd : c ≤ d) (t : ℝ) :
    (W.constant hcd).metric t = W.metric a ∧ (W.constant hcd).frame t = W.frame a := ⟨rfl,rfl⟩

theorem exists_extension : ∃ c d, c < a ∧ a < d ∧ ∃ V : WindowData c d C_S K C_A,
    V.metric a = W.metric a ∧ V.frame a = W.frame a :=
  ⟨a-1,a+1,by linarith,by linarith,W.constant (by linarith),W.constant_slice _ a⟩

end WindowData
end Curvature.Coulomb
