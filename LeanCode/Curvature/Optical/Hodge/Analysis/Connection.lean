import Curvature.Optical.Hodge.Analysis.Frame

/-!
# Connection in orthonormal lists over either scalar field

Definition 76.1 (`st:hodge:setting`), parts (6) and (7). Lower
upper slots in the parallel frame. The skew connection then acts by
the same replacement rule in each old slot. The additional derivative
slot is the first index, separate from the word of old indices.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X)
open Sharp.Frame (Word)

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

namespace Components

def replace (k : Fin r) (B : Fin 2 → Fin 2 → ℝ) (u : Components 𝕜 r) : Components 𝕜 r :=
  WithLp.toLp 2 fun w => ∑ j, B j (w k) • u (Function.update w k j)

def action (B : Fin 2 → Fin 2 → ℝ) (u : Components 𝕜 r) : Components 𝕜 r :=
  ∑ k, replace k B u

theorem action_apply (B : Fin 2 → Fin 2 → ℝ) (u : Components 𝕜 r) (w : Word r) :
    action B u w = ∑ k, ∑ j, B j (w k) • u (Function.update w k j) :=
  map_sum (EuclideanSpace.proj w : Components 𝕜 r →L[𝕜] 𝕜) (fun k => replace k B u) Finset.univ

theorem action_real (B : Fin 2 → Fin 2 → ℝ) (u : Components ℝ r) :
    action B u = Sharp.Frame.Slot.action B u := rfl

theorem action_add (B : Fin 2 → Fin 2 → ℝ) (u v : Components 𝕜 r) :
    action B (u + v) = action B u + action B v := by
  apply PiLp.ext
  intro w
  simp only [action_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]

theorem action_smul (B : Fin 2 → Fin 2 → ℝ) (c : 𝕜) (u : Components 𝕜 r) :
    action B (c • u) = c • action B u := by
  apply PiLp.ext
  intro w
  simp only [action_apply, PiLp.smul_apply, Finset.smul_sum, smul_comm _ c]

@[simp] theorem action_zero (B : Fin 2 → Fin 2 → ℝ) :
    action B (0 : Components 𝕜 r) = 0 := by
  apply PiLp.ext
  intro w
  simp [action_apply]

private theorem replace_skew (k : Fin r) (B : Fin 2 → Fin 2 → ℝ)
    (hs : ∀ i j, B i j = -B j i) (u v : Components 𝕜 r) :
    ⟪replace k B u, v⟫_𝕜 = -⟪u, replace k B v⟫_𝕜 := by
  have he (f : Word r → Fin 2 → 𝕜) :
      (∑ w, ∑ i, f w i) = ∑ w, ∑ i, f (Function.update w k i) (w k) := by
    simpa only [Fintype.sum_prod_type] using!
      ((Sharp.Frame.Slot.exchange k).sum_comp (fun p => f p.1 p.2)).symm
  have h (u : Components 𝕜 r) (w : Word r) :
      replace k B u w = ∑ i, B i (w k) • u (Function.update w k i) := rfl
  simp only [PiLp.inner_apply,h,sum_inner,inner_sum,inner_smul_left_eq_smul,inner_smul_right_eq_smul]
  rw [he]
  simp only [Function.update_self,Function.update_idem,Function.update_eq_self,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by rw [hs,neg_smul]

theorem action_skew (B : Fin 2 → Fin 2 → ℝ) (hs : ∀ i j, B i j = -B j i) (u v : Components 𝕜 r) :
    ⟪action B u,v⟫_𝕜 = -⟪u,action B v⟫_𝕜 := by
  rw [action,action,sum_inner,inner_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => replace_skew k B hs u v

theorem action_smooth {B : X → Fin 2 → Fin 2 → ℝ}
    (hB : ∀ i j, ContDiff ℝ ∞ (fun x => B x i j))
    {u : X → Components 𝕜 r} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => action (B x) (u x)) := by
  refine (contDiff_piLp 2).mpr fun w => ?_
  simp only [action_apply]
  exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    (hB _ _).smul ((contDiff_piLp 2).mp hu _)

end Components

namespace Setting

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) (ht : t ∈ Icc 0 s)

local notation "V" => Components 𝕜 r
local notation "W" => Gradient 𝕜 r

def conn (u : X → V) (x : X) (i : Fin 2) : V :=
  fderiv ℝ u x (H.e t x i) - Components.action (fun j k => H.omega ht i j k x) (u x)

def grad (u : X → V) (x : X) : W := WithLp.toLp 2 (H.conn ht u x)

def negTrace (Z : X → W) (x : X) : V :=
  -∑ i, (H.conn ht (fun y => Z y i) x i +
    (H.γ_metric ht).divergence (H.axis t i) x • Z x i)

theorem negTrace_eq (Z : X → W) (x : X) :
    H.negTrace ht Z x = -∑ i, (H.conn ht (fun y => Z y i) x i -
      ∑ j, H.omega ht i j i x • Z x j) := by
  simp only [negTrace,H.axis_divergence ht,Finset.sum_smul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => H.omega ht j j i x • Z x i)]
  congr 2
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [H.omega_skew,neg_smul]

theorem conn_smooth {u : X → V} (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => H.conn ht u x i) :=
  ((hu.fderiv_right (by simp)).clm_apply (H.axis_regular ht i)).sub
    (Components.action_smooth (fun j k => H.omega_smooth ht i j k) hu)

theorem grad_smooth {u : X → V} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (H.grad ht u) :=
  (contDiff_piLp 2).mpr (H.conn_smooth ht hu)

theorem negTrace_smooth {Z : X → W} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (H.negTrace ht Z) := by
  simp_rw [funext (H.negTrace_eq ht Z)]
  refine (ContDiff.sum fun i _ => (H.conn_smooth ht ((contDiff_piLp 2).mp hZ i) i).sub ?_).neg
  exact ContDiff.sum fun j _ => (H.omega_smooth ht i j i).smul ((contDiff_piLp 2).mp hZ j)

end Setting
end Curvature.Optical.Hodge
