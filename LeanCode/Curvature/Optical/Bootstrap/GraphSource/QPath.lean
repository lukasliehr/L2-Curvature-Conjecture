import Curvature.Optical.Bootstrap.GraphSource.Torsion

/-!
# Continuity of the torsion source

Contract continuous L⁴ paths using the continuous bilinear map into
L². The beta input uses instead the coordinate L² path from the
prefix. No bound on the time supremum of that path is required.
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

open CutTrace (first second)
open Tensor (oneFormEquiv)
open Sharp.Frame (Word)
open Massive.Correction.Bilinear (read_list read_apply second_list)

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

theorem product {q r : ℕ} {u : PlaneEvent → ListSpace q} {v : PlaneEvent → ListSpace r}
    {B L : ℝ} (hu : Quartic s u B) (hv : Quartic s v L) (i : Word q) (j : Word r) :
    ClassicalPath (s := s) (fun z => u z i * v z j) := by
  obtain ⟨a,ha,ha'⟩ := hu
  obtain ⟨b,hb,hb'⟩ := hv
  let R : ListSpace q →L[ℝ] ℝ := EuclideanSpace.proj i
  let S : ListSpace r →L[ℝ] ℝ := EuclideanSpace.proj j
  let T := ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ
  let U := T.holderL (volume : Measure X) 4 4 2
  have hc := (U.continuous.comp ((R.compLpL 4 volume).continuous.comp ha)).clm_apply
    ((S.compLpL 4 volume).continuous.comp hb)
  refine ⟨_,hc,fun t => ?_⟩
  refine (T.coeFn_holder (r := 2) (R.compLpL 4 volume (a t)) (S.compLpL 4 volume (b t))).trans ?_
  filter_upwards [R.coeFn_compLpL (a t),S.coeFn_compLpL (b t),(ha' t).1,(hb' t).1]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

theorem neg {u : PlaneEvent → ℝ} (h : ClassicalPath (s := s) u) :
    ClassicalPath (s := s) (fun z => -u z) :=
  h.map (-ContinuousLinearMap.id ℝ ℝ)

theorem quadratic_path (i : Fin 2) : ClassicalPath (s := s) (quadratic A i) := by
  have hc := quartic (mul_nonneg (Low.flat_pos K₀ 2).le A.positive.le)
    (Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting)).continuousOn
    A.chi_flat C A.duration
  have hk := quartic (mul_nonneg (Low.flat_pos K₀ 1).le A.positive.le)
    (Massive.Commutator.list_smooth A.setting A.setting.kappaBar_smooth).continuousOn
    (A.flat_size A.setting.kappaBar_smooth A.kappaBar) C A.duration
  have hr (j : Fin 2) := (product hc hk ![j,j] ![i]).add (neg (product hc hk ![i,j] ![j]))
  refine ((hr 0).add (hr 1)).congr ?_
  intro z _
  simp only [quadratic,Fin.sum_univ_two,← read_list,read_apply,second_list,sub_eq_add_neg]

theorem outgoing_entry (j : Fin 2) : ClassicalPath (s := s)
    (fun z => oneFormEquiv X (A.setting.β z) (basis j)) := by
  let T : ListSpace (0+1) →L[ℝ] ℝ := EuclideanSpace.proj ![j]
  refine (A.bounds.continuous.beta.map T).congr ?_
  intro z _
  exact Defect.one basis _ ![j]

theorem outgoing_path (i : Fin 2) : ClassicalPath (s := s) (first A.setting A.setting.β i) := by
  have hp (j : Fin 2) := (outgoing_entry A j).smul (CutTrace.entry_smooth A.setting i j).continuousOn
    (entry_le A i j)
  refine ((hp 0).add (hp 1)).congr ?_
  intro z _
  have he := congrArg (oneFormEquiv X (A.setting.β z))
    (Sobolev.sum_coord_axis (A.setting.e z.1 z.2 i))
  have hb (j : Fin 2) : Sobolev.axis j = basis j := by simp [basis,Sobolev.axis]
  simp only [map_add,map_smul,smul_eq_mul,hb,Fin.sum_univ_two] at he
  exact he

theorem torsion_path (i : Fin 2) :
    ClassicalPath (s := s) (first A.setting A.setting.torsionQ i) := by
  have hn := A.setting.n_smooth.continuousOn
  have hb : ∀ z ∈ Planar.strip s, ‖A.setting.n z‖ ≤ massiveCost K₀ :=
    fun z hz => Massive.Correction.Bilinear.n_le A.massive hz
  exact (((neg (outgoing_path A i)).add (quadratic_path A i)).smul hn hb).congr
    fun _ hz => (torsion A hz i).symm

theorem Q_path : ClassicalPath (s := s) (A.setting.list A.setting.torsionQ) := by
  let T (i : Fin 2) : ℝ →L[ℝ] ListSpace 1 :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single ![i] 1)
  refine (((torsion_path A 0).map (T 0)).add ((torsion_path A 1).map (T 1))).congr ?_
  intro z _
  apply PiLp.ext
  intro w
  have hw : w = ![0] ∨ w = ![1] := by
    have he : w = ![w 0] := by funext i; fin_cases i; rfl
    have h : w 0 = 0 ∨ w 0 = 1 := by omega
    rw [he]
    rcases h with h|h <;> rw [h] <;> simp
  have hn : (![0] : Word 1) ≠ ![1] := by decide
  rcases hw with rfl|rfl <;>
    simp [T,hn,Ne.symm hn,Hodge.Setting.list,Defect.one,first]

end Curvature.Optical.Bootstrap.GraphSource
