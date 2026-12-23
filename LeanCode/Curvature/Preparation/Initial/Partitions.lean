import Curvature.Preparation.Initial.Caps

/-!
# Borel partitions for the initial inverse

Lemma `st:ff208-1:partitions`. The coarse and fine partitions of `st:scalar-assembly:setting`(N5)
are the indicators of the family fixed in `st:ff208-1:caps`. The coarse centres enumerate
`Z_{1/32}`, where the support radius is `1/32 = τ₁/16`. The fine partition at every width h uses
`Z_h`, whose supports have radius `h ≤ 16h`. The ordered pairs of coarse centres with dot product
below `-1+τ₁` are the pairs of `Partitions.opposite`.
-/

open Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Preparation

open Angular (Space Sphere planeAt)
open Initial.ScalarAssembly (Fine Frames Partition Partitions Width)

/-- The coarse width `1/32`. -/
def coarseWidth : Width := ⟨1/32,by norm_num⟩

/-- The centres of the coarse partition, an enumeration of `Z_{1/32}`. -/
def coarseCenter (s : Fin (capPartition coarseWidth).Z.card) : Sphere :=
  ((capPartition coarseWidth).Z.equivFin.symm s).val

/-- The coarse weights, the indicators of the parts at the radius `1/32`. -/
def coarsePartition : Partition coarseCenter (1/32) :=
  let P := (capPartition coarseWidth).toPartition (le_refl (1/32 : ℝ))
  let e := (capPartition coarseWidth).Z.equivFin.symm
  { weight := fun s => P.weight (e s)
    borel := fun s => P.borel (e s)
    nonneg := fun s => P.nonneg (e s)
    unity := fun ω => (e.sum_comp fun ν => P.weight ν ω).trans (P.unity ω)
    support := fun s => P.support (e s) }

/-- The fine partition at the width h, the indicators of the parts at the radius h. -/
def finePartition (h : Width) : Fine 16 h where
  Z := (capPartition h).Z
  separated ν ν' hn := by
    rw [Subtype.dist_eq,dist_eq_norm]
    exact (capPartition h).separated _ ν.property _ ν'.property (Subtype.coe_injective.ne hn)
  eta := (capPartition h).toPartition (by linarith [h.property.1])

/-- The partitions with `τ₁ = 1/2`, `ρ₀ = 1/32`, `C₁ = 16`. -/
def initialPartitions : Partitions where
  τ := 1/2
  ρ := 1/32
  C := 16
  threshold := by norm_num
  radius := by norm_num
  constant := by norm_num
  N := (capPartition coarseWidth).Z.card
  positive := Finset.card_pos.mpr (capPartition coarseWidth).nonempty
  center := coarseCenter
  alpha := coarsePartition
  fine := finePartition

/-- **Lemma** `st:ff208-1:partitions`. There are linear isometries `E_ν` from the plane onto the
orthogonal complement of ν for all directions, and coarse and fine partitions with `τ₁ = 1/2`,
`ρ₀ = 1/32` and `C₁ = 16`. The fine partitions exist for every real `0 < h ≤ 1`. All weights are the
indicators of the partitions fixed in `st:ff208-1:caps`, the coarse ones at the radius `1/32` and
the fine ones at the radius h. -/
theorem initial_partitions : ∃ (E : Frames) (N : Partitions),
    ((∀ (ν : Sphere) y, ‖(E ν y : Space)‖ = ‖y‖ ∧ ⟪(E ν y : Space),(ν : Space)⟫ = 0) ∧
      ∀ (ν : Sphere) (v : Space), ⟪v,(ν : Space)⟫ = 0 → ∃ y, (E ν y : Space) = v) ∧
    (N.τ = 1/2 ∧ N.ρ = 1/32 ∧ N.C = 16) ∧
    (∀ s, ∃ ν : (capPartition coarseWidth).Z, N.center s = ν.val ∧
      N.alpha.weight s = ((capPartition coarseWidth).cell ν).indicator fun _ => 1) ∧
    ∀ h : Width, (N.fine h).Z = (capPartition h).Z ∧ ∀ ν : (N.fine h).Z,
      ∃ hν : ν.val ∈ (capPartition h).Z,
        (N.fine h).eta.weight ν = ((capPartition h).cell ⟨ν.val,hν⟩).indicator fun _ => 1 := by
  refine ⟨Initial.ScalarAssembly.frames,initialPartitions,⟨fun ν y => ⟨?_,?_⟩,fun ν v hv => ?_⟩,
    ⟨rfl,rfl,rfl⟩,fun s => ⟨(capPartition coarseWidth).Z.equivFin.symm s,rfl,rfl⟩,
    fun h => ⟨rfl,fun ν => ⟨ν.property,rfl⟩⟩⟩
  · exact (Initial.ScalarAssembly.frames ν).norm_map y
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      ((Angular.planeAt_eq ν).le (Initial.ScalarAssembly.frames ν y).property)
  · have h : v ∈ planeAt ν :=
      (Angular.planeAt_eq ν).ge (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv)
    exact ⟨(Initial.ScalarAssembly.frames ν).symm ⟨v,h⟩,
      by rw [LinearIsometryEquiv.apply_symm_apply]⟩

end Curvature.Preparation
