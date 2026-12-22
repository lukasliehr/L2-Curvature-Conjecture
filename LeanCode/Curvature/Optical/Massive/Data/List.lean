import Curvature.Optical.Massive.Data.Basic

/-!
# Full frame maps and orthogonal sums

Read all the real summands in one orthonormal frame. An arbitrary
finite orthogonal sum of parallel projections is again parallel.
This includes the two copies used for complexification, as well as
an empty list.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace Word components)

variable {ι : Type*} [Fintype ι] {K : ℝ} (L : Leaf K)

def frame (p q : ι → ℕ) (x : X) : Full p q ≃ₗ[ℝ] Ambient p q where
  toFun u := WithLp.toLp 2 fun i => components (L.e x) (p i) (q i) (u i)
  invFun v i := (components (L.e x) (p i) (q i)).symm (v i)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := PiLp.ext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' u v := PiLp.ext fun i => map_add (components (L.e x) (p i) (q i)) (u i) (v i)
  map_smul' c u := PiLp.ext fun i => map_smul (components (L.e x) (p i) (q i)) c (u i)

variable {p q : ι → ℕ}

omit [Fintype ι] in
theorem frame_apply (x : X) (F : Full p q) (i : ι) :
    frame L p q x F i = components (L.e x) (p i) (q i) (F i) := rfl

theorem frame_inner (x : X) (F G : Full p q) :
    ⟪frame L p q x F,frame L p q x G⟫_ℝ =
      ∑ i, Tensor.metricPair (L.flat x) (p i) (q i) (F i) (G i) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (L.pairing x (F i) (G i)).symm

theorem frame_norm_sq (x : X) (F : Full p q) :
    ‖frame L p q x F‖^2 = ∑ i, Tensor.metricNorm (L.flat x) (F i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [frame_apply,L.length_eq]

theorem frame_regular (F : X → Full p q) :
    ContDiff ℝ ∞ (fun x => frame L p q x (F x)) ↔
      ∀ i, Sharp.Frame.Regular (fun x => F x i) :=
  (contDiff_piLp 2).trans (forall_congr' fun i => (L.smooth_iff (fun x => F x i)).symm)

namespace Projection
variable {L} (R : Projection L p q)

def tensor (x : X) : Full p q →ₗ[ℝ] Full p q :=
  ((frame L p q x).symm.toLinearMap.comp (R.P x).toLinearMap).comp (frame L p q x).toLinearMap

theorem tensor_frame (x : X) (F : Full p q) :
    frame L p q x (R.tensor x F) = R.P x (frame L p q x F) :=
  LinearEquiv.apply_symm_apply _ _

theorem tensor_smooth (F : X → Full p q)
    (hF : ∀ i, Sharp.Frame.Regular (fun x => F x i)) :
    ∀ i, Sharp.Frame.Regular (fun x => R.tensor x (F x) i) := by
  rw [← frame_regular L (fun x => R.tensor x (F x))]
  simp only [R.tensor_frame]
  exact R.project_smooth ((frame_regular L F).mpr hF)

section Sum
variable {J : Type*} [Fintype J] {I : J → Type*} [∀ i, Fintype (I i)]
    (a b : ∀ j, I j → ℕ) (S : ∀ j, Projection L (a j) (b j))

abbrev flatten (a : ∀ j, I j → ℕ) (i : Σ j, I j) := a i.1 i.2

def row (j : J) (u : Ambient (flatten a) (flatten b)) : Ambient (a j) (b j) :=
  WithLp.toLp 2 fun i => u ⟨j,i⟩

theorem row_smooth {u : X → Ambient (flatten a) (flatten b)} (hu : ContDiff ℝ ∞ u) (j : J) :
    ContDiff ℝ ∞ (fun x => row a b j (u x)) :=
  (contDiff_piLp 2).mpr fun i => (contDiff_piLp 2).mp hu ⟨j,i⟩

theorem row_inner (u v : Ambient (flatten a) (flatten b)) :
    ⟪u,v⟫_ℝ = ∑ j, ⟪row a b j u,row a b j v⟫_ℝ := by
  simp only [PiLp.inner_apply,Fintype.sum_sigma]
  rfl

def diagonal (x : X) : Ambient (flatten a) (flatten b) →L[ℝ] Ambient (flatten a) (flatten b) :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => (S i.1).P x (row a b i.1 u) i.2
    map_add' u v := PiLp.ext fun i => congrArg (fun w : Ambient (a i.1) (b i.1) => w i.2)
      (map_add ((S i.1).P x) (row a b i.1 u) (row a b i.1 v))
    map_smul' c u := PiLp.ext fun i => congrArg (fun w : Ambient (a i.1) (b i.1) => w i.2)
      (map_smul ((S i.1).P x) c (row a b i.1 u)) }

theorem diagonal_row (x : X) (u : Ambient (flatten a) (flatten b)) (j : J) :
    row a b j (diagonal a b S x u) = (S j).P x (row a b j u) := rfl

def sum : Projection L (flatten a) (flatten b) where
  P := diagonal a b S
  smooth := by
    refine contDiff_clm_apply_iff.mpr fun u => (contDiff_piLp 2).mpr fun i => ?_
    exact (contDiff_piLp 2).mp
      ((S i.1).smooth.clm_apply (contDiff_const (c := row a b i.1 u))) i.2
  idem x u := PiLp.ext fun i => congrArg (fun w : Ambient (a i.1) (b i.1) => w i.2)
    ((S i.1).idem x (row a b i.1 u))
  symm x u v := by
    rw [row_inner a b,row_inner a b u]
    exact Finset.sum_congr rfl fun j _ => (S j).symm x (row a b j u) (row a b j v)
  parallel u hu x v := PiLp.ext fun i => congrArg (fun w : Ambient (a i.1) (b i.1) => w i.2)
    ((S i.1).parallel (fun y => row a b i.1 (u y)) (row_smooth a b hu i.1) x v)

end Sum

def complex : Projection L (flatten (fun _ : Fin 2 => p)) (flatten (fun _ : Fin 2 => q)) :=
  sum _ _ (fun _ => R)

end Projection
end Curvature.Optical.Massive
