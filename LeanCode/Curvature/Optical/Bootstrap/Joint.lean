import Curvature.Optical.Bootstrap.Joint.Close
import Curvature.Optical.Bootstrap.Joint.Known
import Curvature.Optical.Bootstrap.Joint.Operator.Bound
import Curvature.Optical.Bootstrap.Joint.Remainder
import Curvature.Optical.Bootstrap.Resolvent

/-!
# Joint bound for the trace gradient and mass

Lemma `st:fd112-2:mass`. The two operators are fixed on the product
space before the Fourier sums are estimated. Only after the joint
iteration do their images enter the two known remainders. Retain the
same block family and the same continuous traces at every time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time Q primitive)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy M)
open Resolvent (Slab mixed gradient)
open Sobolev (Gradient L2Class)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier)
open Integrated (term)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Resolvent (gradientEnergy gradientWords Decomposes pairEnergy)
open Massive (heatCost heatCost_one)
open Massive.EnergyProduct (restrict)
open Scalar (add_bound)

variable {K R Cₛ : ℝ} (I : Inputs A K)

def limit (K₀ K : ℝ) := radius (responseCost K₀ K K)
def pathCost (K₀ : ℝ) (p : Profiles) (K : ℝ) := traceCost K₀ p (knownCost K₀ K)

theorem limit_pos (K₀ K : ℝ) : 0 < limit K₀ K :=
  radius_pos (responseCost_one _ _ _)

theorem pathCost_nonneg (K₀ : ℝ) (p : Profiles) (K : ℝ) : 0 ≤ pathCost K₀ p K :=
  traceCost_nonneg _ _ (zero_le_one.trans (knownCost_one _ _))

include I in
theorem paths (hs : h + η ≤ limit K₀ K) :
    ClassicalPath (s := s) (A.setting.list A.w) ∧ ClassicalPath (s := s) A.mass ∧
      A.besov (A.setting.list A.w) + A.besov A.mass ≤ ENNReal.ofReal (pathCost K₀ p K * η) := by
  obtain ⟨ht,hm⟩ := known A I
  obtain ⟨hf,hg⟩ := response A I.chi.operator I.zeta.operator
  exact close A I (zero_le_one.trans (knownCost_one _ _)) ht hm hf hg
    (small_response (responseCost_one _ _ _) hs)

def blocks :=
  A.comparison.B0 p (restrict s (A.setting.list A.w)) +
  A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass)))

def blockCost (K₀ : ℝ) (p : Profiles) (K : ℝ) :=
  max (heatCost (massiveCost K₀) 1 p) (heatCost (massiveCost K₀) 0 p) * pathCost K₀ p K

theorem blockCost_nonneg (K₀ : ℝ) (p : Profiles) (K : ℝ) : 0 ≤ blockCost K₀ p K :=
  mul_nonneg (le_max_of_le_left (zero_le_one.trans (heatCost_one _ _ _))) (pathCost_nonneg _ _ _)

theorem heat (hw : ClassicalPath (s := s) (A.setting.list A.w))
    (hm : ClassicalPath (s := s) A.mass)
    (hb : A.besov (A.setting.list A.w) + A.besov A.mass ≤ ENNReal.ofReal (pathCost K₀ p K * η)) :
    blocks A ≤ ENNReal.ofReal (blockCost K₀ p K * η) := by
  let L := max (heatCost (massiveCost K₀) 1 p) (heatCost (massiveCost K₀) 0 p)
  have hn : 0 ≤ L := le_max_of_le_left (zero_le_one.trans (heatCost_one _ _ _))
  rw [blockCost,mul_assoc,ENNReal.ofReal_mul hn]
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [mul_add]
  exact add_le_add ((w_heat A hw).2.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
    ((mass_heat A hm).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _))

def sizeOnFace {r : ℕ} (P G : PlaneEvent → Grad r) :=
  gradientEnergy A P + A.comparison.P0 p (restrict s (gradientWords r ∘ G))

structure Decomposition {r : ℕ} (F : PlaneEvent → ListSpace r)
    (P G : PlaneEvent → Grad r) : Prop where
  primitive : StronglyMeasurable P
  error : StronglyMeasurable G
  mem : MemLp G 2 (slab s)
  weak : Hodge.WeakTime s P (Resolvent.gradient A F - G)

def rays := Q s (A.setting.list A.setting.χ) + Q s (A.setting.list A.setting.zeta)

structure Conclusion (B : ℝ) (Pχ Gχ : PlaneEvent → Grad 2) (Pζ Gζ : PlaneEvent → Grad 1) : Prop where
  w : ClassicalPath (s := s) (A.setting.list A.w)
  mass : ClassicalPath (s := s) A.mass
  chi : Decomposition A (A.setting.list A.setting.χ) Pχ Gχ
  zeta : Decomposition A (A.setting.list A.setting.zeta) Pζ Gζ
  bound : blocks A + rays A + sizeOnFace A Pχ Gχ + sizeOnFace A Pζ Gζ ≤ ENNReal.ofReal (B*η)

def cost (K₀ : ℝ) (p : Profiles) (K : ℝ) :=
  blockCost K₀ p K + remainderCost K₀ p 2 K (Resolvent.fieldCost K₀) (pathCost K₀ p K) +
    remainderCost K₀ p 1 K (Resolvent.fieldCost K₀) (pathCost K₀ p K)

theorem cost_one (K₀ : ℝ) (p : Profiles) (K : ℝ) : 1 ≤ cost K₀ p K :=
  (remainderCost_one _ _ _ _ _ _).trans (le_add_of_nonneg_left
    (add_nonneg (blockCost_nonneg _ _ _) (remainderCost_nonneg _ _ _ _ _ _)))

include I in
theorem conclusion (hs : h + η ≤ limit K₀ K) :
    ∃ Pχ Gχ Pζ Gζ, Conclusion A (cost K₀ p K) Pχ Gχ Pζ Gζ := by
  obtain ⟨hw,hm,hb⟩ := paths A I hs
  have hw' := (w_heat A hw).1.trans (le_self_add.trans hb)
  have hm' := (mass_heat A hm).1.trans (le_add_self.trans hb)
  obtain ⟨g,hg,hg',hg'',hχ⟩ := remainder A I.chi (.inr rfl)
    (Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting))
    (Resolvent.chi_energy A) hw'
  obtain ⟨u,hu,hu',hu'',hζ⟩ := remainder A I.zeta (.inl rfl)
    (Massive.Commutator.list_smooth A.setting A.setting.zeta_smooth) (Resolvent.zeta_energy A) hm'
  refine ⟨I.Pχ,g,I.Pζ,u,hw,hm,⟨I.chi.primitive,hg,hg',hg''⟩,
    ⟨I.zeta.primitive,hu,hu',hu''⟩,?_⟩
  have hn := blockCost_nonneg K₀ p K
  have he := add_bound (add_nonneg hn (remainderCost_nonneg _ _ _ _ _ _))
    (remainderCost_nonneg _ _ _ _ _ _) A.positive.le
    (add_bound hn (remainderCost_nonneg _ _ _ _ _ _) A.positive.le (heat A hw hm hb) hχ) hζ
  unfold rays sizeOnFace
  exact le_trans (le_of_eq (by ac_rfl)) he

/-- All choices precede the face, the two real paths and their representatives. -/
theorem mass {c : ℝ} (hR : Resolvent.Both C K₀ c R) (hC : 0 < Cₛ)
    (p : Profiles) :
    ∃ c' B : ℝ, 0 < c' ∧ 1 ≤ B ∧
      ∀ {h η s : ℝ} (A : SmallFace C p K₀ h η s), h + η ≤ min c c' →
        ∀ {w e : PlaneEvent → X}, Hodge.WeakTime s w (GraphPair.scalarDatum A - e) →
          pairEnergy A w + mixed C s e ≤ ENNReal.ofReal (Cₛ*η) →
          ∃ Pχ Gχ Pζ Gζ, Conclusion A B Pχ Gχ Pζ Gζ := by
  refine ⟨limit K₀ (inputCost K₀ R Cₛ),cost K₀ p (inputCost K₀ R Cₛ),
    limit_pos _ _,cost_one _ _ _,?_⟩
  intro h η s A hs w e hw hb
  obtain ⟨hr,hy⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := hR A hr
  obtain ⟨J⟩ := inputs A h₁ h₂ hC hw hb
  exact conclusion A J hy

end Curvature.Optical.Bootstrap.Joint
