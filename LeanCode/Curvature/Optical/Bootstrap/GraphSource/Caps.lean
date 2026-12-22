import Curvature.Optical.Bootstrap.GraphSource.Expression

/-!
# Closing the Bianchi transport equation at both time caps

Separate the as yet required interior transport identity from its
extension to the closed strip. Smoothness identifies the prescribed
one-sided derivatives and permits testing the actual first block on
each cut, without a change of representatives.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open SectionCurl.Commutator (D T D_time D_smooth)
open Massive (block₁)
open Sharp.Frame (Slab)
open CutTrace (sigma)

local notation "J" => Time.Domain.closedInterval A.duration
local notation "U" => Planar.strip s

theorem partialSlot_smooth {g : PlaneEvent → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin 2) : ContDiffOn ℝ ∞ (partialSlot A g i) U :=
  (Slab.spatial (f := fun t x => g (t,x)) A.duration hg).clm_apply (A.setting.parallel.smooth i)

theorem adjoint_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (adjointEntry A i) U := by
  have hn := A.setting.n_smooth
  exact (partialSlot_smooth A (hn.mul (rho_smooth A)) i).neg.add
    ((contDiffOn_const (c := orientation i)).mul (partialSlot_smooth A
      (hn.mul (sigma_smooth A)) (flipIndex i)))

theorem transport_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (transportEntry A i) U :=
  ((adjoint_smooth A i).add (A.setting.n_smooth.mul (b₀_smooth A i))).congr fun z hz => by
    rw [← cancellation A hz, errorEntry_eq]

def rate (z : PlaneEvent) : W₁ :=
  WithLp.toLp 2 (0,WithLp.toLp 2 fun i => (transportEntry A i z : ℂ))

theorem rate_smooth : ContDiffOn ℝ ∞ (rate A) U := by
  have he (z) : rate A z = slot 0 (transportEntry A 0 z) + slot 1 (transportEntry A 1 z) := by
    apply Massive.W₁_ext <;> simp [rate,slot,insert]
  exact (((slot 0).contDiff.comp_contDiffOn (transport_smooth A 0)).add
    ((slot 1).contDiff.comp_contDiffOn (transport_smooth A 1))).congr (fun z _ => he z)

/-- The remaining geometric step only needs an interior time derivative. -/
def Interior : Prop :=
  ∀ t ∈ Ioo 0 s, ∀ x : X, HasDerivAt (fun r => incoming A (r,x)) (rate A (t,x)) t

theorem extend (hi : Interior A) :
    EqOn (D J T (incoming A)) (rate A) U := by
  have hc := (D_smooth («J» := J) T (incoming_smooth A)).continuousOn
  have he : EqOn (D J T (incoming A)) (rate A) (Ioo 0 s ×ˢ (univ : Set X)) := by
    rintro ⟨t,x⟩ hx
    have ht : t ∈ Icc 0 s := Ioo_subset_Icc_self hx.1
    have hd := D_time («J» := J) (incoming_smooth A) (z := (t,x)) (ClosedData.mem ht)
    have hdiff := uniqueDiffOn_Icc A.duration t ht
    exact (hd.derivWithin hdiff).symm.trans ((hi t hx.1 x).hasDerivWithinAt.derivWithin hdiff)
  have hs : U ⊆ closure (Ioo 0 s ×ˢ (univ : Set X)) := by
    rw [closure_prod_eq,closure_Ioo A.duration.ne,closure_univ]
  exact he.of_subset_closure hc (rate_smooth A).continuousOn
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) hs

theorem classical (hi : Interior A) (t : Time s) (x : X) :
    HasDerivWithinAt (fun r => incoming A (r,x))
      (block₁.expr (A.family.slice t).toPlane (fun y => datum A (t,y)) x + error A (t,x))
      (Icc 0 s) t := by
  have ht := ClosedData.mem (p := (t.val,x)) t.property
  have hd := D_time («J» := J) (incoming_smooth A) ht
  rw [extend A hi ht] at hd
  rw [expression]
  exact hd

def localField {u : PlaneEvent → W₁} (hu : ContDiffOn ℝ ∞ u (Planar.strip s))
    (t : Time s) : L1Loc 2 ℂ W₁ :=
  L1Loc.ofFunction ℂ (CutTrace.smooth_slice hu t.property).continuous.locallyIntegrable

theorem distribution (hi : Interior A) (t : Time s) :
    L1Loc.injection (localField (D_smooth («J» := J) T (incoming_smooth A)) t) =
      block₁.weakExpr (A.family.slice t).toPlane (localField (datum_smooth A) t) +
      L1Loc.injection (localField (error_smooth A) t) := by
  unfold localField
  rw [block₁.weakExpr_smooth _ (CutTrace.smooth_slice (datum_smooth A) t.property),← map_add]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  refine (L1Loc.repr_ofFunction ℂ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_add _ _).symm)
  refine EventuallyEq.trans ?_ (((L1Loc.repr_ofFunction ℂ _).add (L1Loc.repr_ofFunction ℂ _)).symm)
  exact .of_forall fun x => (extend A hi (ClosedData.mem (p := (t.val,x)) t.property)).trans
    (expression A t x).symm

end Curvature.Optical.Bootstrap.GraphSource
