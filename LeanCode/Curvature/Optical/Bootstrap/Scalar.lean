import Curvature.Optical.Bootstrap.Scalar.Acceleration
import Curvature.Optical.Bootstrap.Scalar.Estimates
import Curvature.Optical.Bootstrap.WeakRay

/-!
# Lapse acceleration and the scalar curvature pair

Lemma `st:fd112-2:scalar`. The two ray estimates use the same face.
Keep the paths produced by the graph inverse, including the actual
continuous traces and the product representatives of both terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Sobolev (L2Class Hs Gradient)
open Resolvent (mixed pairEnergy)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B L c : ℝ} {A : SmallFace C p K₀ h η s}
    {W : Time s → Hs.realSpace 1 2 X} {D : Time s → L2Class 2 X}
    {w₀ : Hs.realSpace (1/2) 2 X} {E : Time s → Hs.realSpace (1/2) 2 X}
    {w d e : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

theorem GraphPair.Solution.mono (H : GraphPair.Solution A B W D w₀ E w d e) (h : B ≤ L) :
    GraphPair.Solution A L W D w₀ E w d e :=
  { H with
    bound := H.bound.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h A.positive.le)) }

namespace WeakRay

theorem apply_bound (A : SmallFace C p K₀ h η s) {r : ℕ} {F : PlaneEvent → ListSpace r}
    {P G : PlaneEvent → Gradient 2 (ListSpace r)}
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G))
    (hb : energy s F + energy s P + mixed C s G ≤ ENNReal.ofReal (B*η)) :
    Q s F ≤ ENNReal.ofReal (cost K₀ r * B * η) := by
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp (hb.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hf,hp⟩ := ENNReal.add_lt_top.mp h₁
  rw [mul_assoc,ENNReal.ofReal_mul (zero_le_one.trans (cost_one _ _))]
  exact (weak_ray A hF hf hp h₂ hw).trans (mul_le_mul_right hb _)

end WeakRay

namespace Scalar

def cost (K₀ B : ℝ) :=
  max (max B (pairCost K₀ B))
    (WeakRay.cost K₀ 0 * defectCost K₀ + WeakRay.cost K₀ 1 * accelerationCost K₀ (pairCost K₀ B))

theorem cost_one (K₀ B : ℝ) : 1 ≤ cost K₀ B :=
  le_max_of_le_left (le_max_of_le_right (pairCost_one _ _))

def radius (K₀ c : ℝ) := min (1/K₀) c

theorem radius_pos (hk : 1 ≤ K₀) (hc : 0 < c) : 0 < radius K₀ c :=
  lt_min (by positivity) hc

theorem ray_bounds (H : GraphPair.Solution A B W D w₀ E w d e) :
    Q s A.setting.defect + Q s (A.setting.list A.setting.kappaBar) ≤
      ENNReal.ofReal (cost K₀ B * η) := by
  have hd := WeakRay.apply_bound A (defect_smooth A) (defect_weak A) (defect_bound A)
  have hk := WeakRay.apply_bound A
    (Massive.Commutator.list_smooth A.setting A.setting.kappaBar_smooth)
    (acceleration H) (acceleration_bound A (pair_energy H) (pair_mixed H))
  rw [defect_eq A] at hd
  refine (add_le_add hd hk).trans ?_
  have h₀ := WeakRay.cost_one K₀ 0
  have h₁ := WeakRay.cost_one K₀ 1
  have h₂ := defectCost_pos K₀
  have h₃ := accelerationCost_pos K₀ (pairCost K₀ B)
  have hη := A.positive
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le)

structure Conclusion (A : SmallFace C p K₀ h η s) (L : ℝ) (W : Time s → Hs.realSpace 1 2 X)
    (D : Time s → L2Class 2 X) (w₀ : Hs.realSpace (1/2) 2 X)
    (E : Time s → Hs.realSpace (1/2) 2 X) (w d e : PlaneEvent → X) : Prop where
  graph : GraphPair.Solution A L W D w₀ E w d e
  small : K₀ * η ∈ Ioc 0 1
  weak : Hodge.WeakTime s w (GraphPair.scalarDatum A - e)
  rays : Q s A.setting.defect + Q s (A.setting.list A.setting.kappaBar) ≤ ENNReal.ofReal (L * η)
  bound : energy s w + pairEnergy A w + mixed C s e + eLpNorm E 2 (intervalMeasure s) ≤
    ENNReal.ofReal (L*η)

theorem Conclusion.pair (H : Conclusion A L W D w₀ E w d e) :
    pairEnergy A w + mixed C s e ≤ ENNReal.ofReal (L*η) :=
  (add_le_add le_add_self le_rfl).trans (le_self_add.trans H.bound)

theorem scalar (H : GraphPair.OnFaces C K₀ c B)
    (A : SmallFace C p K₀ h η s) (hs : h + η ≤ radius K₀ c) :
    ∃ W D w₀ E w d e, Conclusion A (cost K₀ B) W D w₀ E w d e := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp hs
  obtain ⟨W,D,w₀,E,w,d,e,hg⟩ := H A hr
  have hη := A.positive
  have hk := zero_lt_one.trans_le A.input.one
  have he : η ≤ 1/K₀ := (le_add_of_nonneg_left A.input.ray.1).trans hl
  refine ⟨W,D,w₀,E,w,d,e,hg.mono (le_max_of_le_left (le_max_left _ _)),
    ⟨mul_pos hk hη,?_⟩,pair_weak hg,ray_bounds hg,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hk).mp he
  exact (pair_bound hg).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_of_le_left (le_max_right _ _)) hη.le))

end Scalar
end Curvature.Optical.Bootstrap
