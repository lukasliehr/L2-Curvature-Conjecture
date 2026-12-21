import Curvature.Geometry.InverseMetric
import Curvature.Geometry.Curvature
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Sobolev.Directional
import Curvature.Analysis.MixedProduct.Open

/-!
# Polynomial contractions of ordinary metric jets

For `st:fd030-4:tensor-jets`, give each ordinary metric jet its
derivative order as weight and the metric inverse weight zero.
Every fixed linear or bilinear contraction is independent of the
metric and the base point. All identities hold on arbitrary open
sets where the argument is a smooth nondegenerate metric.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.TensorJets
open Chart (Lin Form IsMetricOn)
open Sobolev (axis directional)

abbrev X := Sobolev.Domain 4
abbrev Field := X → Form X
abbrev Family (V : Type) := Field → X → V

def jet (l : List (Fin 4)) : Family (Form X) := fun g => directional (l.map axis) g

def inverse : Family (Lin (Lin X ℝ) X) := fun g x => (g x).inverse

/-- Homogeneous polynomial contractions in the metric, inverse and jets.
Every summand has the specified total order in its derivative factors. -/
inductive Formula : ℕ → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    Family V → Prop where
  | coord (l : List (Fin 4)) : Formula l.length (jet l)
  | inv : Formula 0 inverse
  | zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :
      Formula n (fun _ _ => (0 : V))
  | add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n} {F G : Family V}
      (hf : Formula n F) (hg : Formula n G) : Formula n (fun g x => F g x + G g x)
  | map {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {n} {F : Family V}
      (hf : Formula n F) (L : Lin V W) : Formula n (fun g x => L (F g x))
  | bilinear {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {n m} {F : Family V} {H : Family W}
      (hf : Formula n F) (hh : Formula m H) (B : Lin V (Lin W Y)) :
      Formula (n+m) (fun g x => B (F g x) (H g x))
  | congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n} {F G : Family V}
      (hf : Formula n F)
      (he : ∀ {g U}, IsMetricOn g U → ∀ x ∈ U, G g x = F g x) : Formula n G

namespace Formula

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n m : ℕ} {F G : Family V} {g : Field} {U : Set X} {x : X}

theorem metric : Formula 0 (fun g => g) := coord []

theorem neg (hf : Formula n F) : Formula n (fun g x => -F g x) :=
  hf.map (-ContinuousLinearMap.id ℝ V)

theorem sub (hf : Formula n F) (hg : Formula n G) :
    Formula n (fun g x => F g x - G g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem apply {A : Family (Lin V W)} (ha : Formula n A) (hf : Formula m F) :
    Formula (n+m) (fun g x => A g x (F g x)) :=
  ha.bilinear hf (ContinuousLinearMap.id ℝ _)

theorem comp {A : Family (Lin W Y)} {B : Family (Lin V W)}
    (ha : Formula n A) (hb : Formula m B) :
    Formula (n+m) (fun g x => (A g x).comp (B g x)) :=
  ha.bilinear hb (ContinuousLinearMap.compL ℝ V W Y)

theorem sum {ι : Type*} (S : Finset ι) {A : ι → Family V} (ha : ∀ i, Formula n (A i)) :
    Formula n (fun g x => ∑ i ∈ S, A i g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (V := V) n)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

theorem smooth (hf : Formula n F) (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (F g) U := by
  induction hf with
  | coord l =>
    induction l with
    | nil => exact hg.smooth
    | cons i l ih =>
      exact (ih.fderiv_of_isOpen hg.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  | inv => exact hg.smooth_inverse
  | zero => exact contDiffOn_const
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | map _ L ih => exact L.contDiff.comp_contDiffOn ih
  | bilinear _ _ B h₁ h₂ => exact Mixed.smooth_product B h₁ h₂
  | congr _ he ih => exact ih.congr (he hg)

theorem diff (hf : Formula n F) (hg : IsMetricOn g U) (hx : x ∈ U) :
    DifferentiableAt ℝ (F g) x :=
  ((hf.smooth hg).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)

end Formula
end Curvature.Graph.TensorJets
