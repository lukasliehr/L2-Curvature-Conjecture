import Curvature.Sharp.Euclidean.Tuples
import Curvature.Sharp.Interpolation

/-!
# Orthogonal sums of lists and their L² classes

The same finite list of summands is used before and after the
L² realization. Both norm identities include the empty family.
The weighted transform formula is an extended equality.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Sums

open Sharp (X hSize)
open Sharp.Euclidean (realSize component component_ae)
open Sobolev (L2Class Hs)

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {μ : Measure X}

def part (i : ι) : Lp (PiLp 2 V) 2 μ →L[ℝ] Lp (V i) 2 μ :=
  (PiLp.proj (𝕜 := ℝ) 2 V i).compLpL 2 μ

theorem part_ae (i : ι) (u : Lp (PiLp 2 V) 2 μ) :
    ⇑(part i u) =ᵐ[μ] fun x => u x i :=
  (PiLp.proj (𝕜 := ℝ) 2 V i).coeFn_compLpL u

omit [∀ i, InnerProductSpace ℝ (V i)] in
theorem merge_mem (v : ∀ i, Lp (V i) 2 μ) :
    MemLp (fun x => WithLp.toLp 2 fun i => v i x) 2 μ :=
  memLp_piLp_iff.mpr fun i => Lp.memLp (v i)

def merge (v : ∀ i, Lp (V i) 2 μ) : Lp (PiLp 2 V) 2 μ :=
  (merge_mem v).toLp _

omit [∀ i, InnerProductSpace ℝ (V i)] in
theorem merge_ae (v : ∀ i, Lp (V i) 2 μ) :
    ⇑(merge v) =ᵐ[μ] fun x => WithLp.toLp 2 fun i => v i x :=
  (merge_mem v).coeFn_toLp

theorem part_merge (v : ∀ i, Lp (V i) 2 μ) (i : ι) : part i (merge v) = v i := by
  apply Lp.ext
  filter_upwards [part_ae i (merge v),merge_ae v] with x hx he
  rw [hx,he]

theorem merge_part (u : Lp (PiLp 2 V) 2 μ) : merge (fun i => part i u) = u := by
  apply Lp.ext
  filter_upwards [merge_ae (fun i => part i u),ae_all_iff.mpr (fun i => part_ae i u)] with x he hh
  rw [he]
  exact PiLp.ext hh

theorem ext {u v : Lp (PiLp 2 V) 2 μ} (h : ∀ i, part i u = part i v) : u = v :=
  (merge_part u).symm.trans ((congrArg merge (funext h)).trans (merge_part v))

theorem square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Lp E 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_sq (u : Lp (PiLp 2 V) 2 μ) :
    ‖u‖^2 = ∑ i, ‖part i u‖^2 := by
  simp_rw [square]
  rw [← integral_finsetSum _ (fun i _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (part i u)).1).mp (Lp.memLp _))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i => part_ae i u)] with x hx
  simp only [hx]
  exact PiLp.norm_sq_eq_of_L2 _ _

def split (μ : Measure X) : Lp (PiLp 2 V) 2 μ ≃ₗᵢ[ℝ] PiLp 2 (fun i => Lp (V i) 2 μ) where
  toFun u := WithLp.toLp 2 fun i => part i u
  invFun v := merge v.ofLp
  left_inv := merge_part
  right_inv v := PiLp.ext (part_merge v.ofLp)
  map_add' u v := PiLp.ext fun i => map_add (part i) u v
  map_smul' c v := PiLp.ext fun i => map_smul (part i) c v
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,norm_sq]
    rfl

variable [∀ i, FiniteDimensional ℝ (V i)]

theorem sobolev_sq (s : ℝ) (u : L2Class 2 (PiLp 2 V)) :
    realSize s u ^ 2 = ∑ i, realSize s (part i u) ^ 2 := by
  let b := fun i => stdOrthonormalBasis ℝ (V i)
  have he (i : ι) (j) :
      component (Pi.orthonormalBasis b) ⟨i,j⟩ u = component (b i) j (part i u) := by
    apply Lp.ext
    filter_upwards [component_ae (Pi.orthonormalBasis b) ⟨i,j⟩ u,
      component_ae (b i) j (part i u),part_ae i u] with x hx hy hh
    rw [hx,hy,hh]
    rfl
  rw [Sharp.Euclidean.realSize_sq (Pi.orthonormalBasis b),Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_congr rfl fun j _ => by rw [he]).trans (Sharp.Euclidean.realSize_sq (b i) s _).symm

end Curvature.Optical.Massive.Sums
