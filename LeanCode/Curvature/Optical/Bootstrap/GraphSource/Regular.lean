import Curvature.Optical.Bootstrap.GraphSource.QBulk
import Curvature.Optical.Massive.FaceTraces.Inputs.Smooth

/-!
# Smooth cut representatives of the curvature entries

For `st:fd113-1:graph-source` the supplied equations on cuts give
smooth representatives including the endpoints. Write each spatial
derivative as a partial derivative plus the action on the old slots.
This avoids any regularity assertion about globally selected charts.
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
open Sharp.Frame (Word SlabField Slab Smooth)
open Massive.FaceTraces.Inputs (connection connection_smooth connection_eq)
open Tensor (oneFormEquiv)

local notation "D" => Planar.strip s

variable {r : ℕ}

def derivative (F : SlabField 0 r) (i : Fin 2) (w : Word r) (z : PlaneEvent) :=
  (∑ j, CutTrace.entry A.setting i j z * fderiv ℝ (CutTrace.read A.setting F w z.1) z.2
    (Sobolev.axis j)) -
  ∑ k, ∑ j, connection A.setting i j (w k) z *
    CutTrace.read A.setting F (Function.update w k j) z.1 z.2

theorem derivative_smooth {F : SlabField 0 r}
    (hf : ∀ w, ContDiffOn ℝ ∞ (fun z : PlaneEvent => CutTrace.read A.setting F w z.1 z.2) D)
    (i : Fin 2) (w : Word r) : ContDiffOn ℝ ∞ (derivative A F i w) D := by
  have hd := Slab.spatial (f := CutTrace.read A.setting F w) A.duration (hf w)
  exact (ContDiffOn.sum fun j _ => (CutTrace.entry_smooth A.setting i j).mul
    (hd.clm_apply (contDiffOn_const (c := Sobolev.axis j)))).sub
    (ContDiffOn.sum fun k _ => ContDiffOn.sum fun j _ =>
      (connection_smooth A.setting i j (w k)).mul (hf _))

theorem derivative_eq {F : SlabField 0 r}
    (hf : ∀ w, ContDiffOn ℝ ∞ (fun z : PlaneEvent => CutTrace.read A.setting F w z.1 z.2) D)
    (ht : t ∈ Icc 0 s) (x : X) (i : Fin 2) (w : Word r) :
    derivative A F i w (t,x) = CutTrace.grad A.setting F ht i w x := by
  rw [CutTrace.grad_formula A.setting ht (fun w => CutTrace.smooth_slice (hf w) ht)]
  simp only [derivative,connection_eq A.setting ht]

theorem one {F : SlabField 0 1} (hf : Smooth s F) (w : Word 1) :
    ContDiffOn ℝ ∞ (fun z : PlaneEvent => CutTrace.read A.setting F w z.1 z.2) D := by
  simp_rw [CutTrace.read_one]
  exact A.assumptions.first_smooth hf _

theorem two {F : SlabField 0 2} (hf : Smooth s F) (w : Word 2) :
    ContDiffOn ℝ ∞ (fun z : PlaneEvent => CutTrace.read A.setting F w z.1 z.2) D := by
  simp_rw [CutTrace.read_two]
  exact A.assumptions.second_smooth hf _ _

theorem derivative_one {F : SlabField 0 1} (hf : Smooth s F) (ht : t ∈ Icc 0 s)
    (x : X) (i j : Fin 2) :
    derivative A F i (fun _ => j) (t,x) = CutTrace.gradOne A.setting F ht i j x := by
  rw [derivative_eq A (one A hf) ht,CutTrace.grad,value_one]
  rfl

theorem derivative_two {F : SlabField 0 2} (hf : Smooth s F) (ht : t ∈ Icc 0 s)
    (x : X) (i j k : Fin 2) :
    derivative A F i ![j,k] (t,x) = CutTrace.gradTwo A.setting F ht i j k x := by
  rw [derivative_eq A (two A hf) ht,CutTrace.grad,value_two]
  rfl

theorem sigma_smooth : ContDiffOn ℝ ∞ (CutTrace.sigma A.setting) D := by
  have hf := one A (CutTrace.kappa_smooth A.setting)
  have hc := A.assumptions.second_smooth (CutTrace.chi_smooth A.setting)
  have hk := A.assumptions.second_smooth A.incoming_smooth
  have hm : ContDiffOn ℝ ∞ (CutTrace.mixed A.setting) D :=
    (ContDiffOn.sum fun j _ => ((hc 0 j).mul (hk 1 j)).sub ((hc 1 j).mul (hk 0 j))).div_const _
  refine (((derivative_smooth A hf 0 (fun _ => 1)).sub
    (derivative_smooth A hf 1 (fun _ => 0))).add hm).congr ?_
  rintro ⟨t,x⟩ hz
  rw [derivative_one A (CutTrace.kappa_smooth A.setting) hz.1,
    derivative_one A (CutTrace.kappa_smooth A.setting) hz.1]
  exact (CutTrace.rows A.setting).normal _ hz.1 _

theorem curvature_row {F : SlabField 0 2} (hf : Smooth s F) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => ∑ j, derivative A F j ![j,i] z) D ∧
    ContDiffOn ℝ ∞ (fun z => ∑ j, derivative A F i ![j,j] z) D ∧
    ContDiffOn ℝ ∞ (CutTrace.trace A.setting F) D ∧
    ContDiffOn ℝ ∞ (CutTrace.dot A.setting F A.setting.kappa i) D := by
  have hd := derivative_smooth A (two A hf)
  have he := A.assumptions.second_smooth hf
  have hk := A.assumptions.first_smooth (CutTrace.kappa_smooth A.setting)
  exact ⟨ContDiffOn.sum fun j _ => hd j ![j,i],ContDiffOn.sum fun j _ => hd i ![j,j],
    ContDiffOn.sum fun j _ => he j j,ContDiffOn.sum fun j _ => (he i j).mul (hk j)⟩

theorem beta_smooth (i : Fin 2) :
    ContDiffOn ℝ ∞ (first A.setting A.setting.β i) D := by
  have hf := CutTrace.chi_smooth A.setting
  obtain ⟨hd,ht,hτ,hp⟩ := curvature_row A hf i
  have hk := A.assumptions.first_smooth (CutTrace.kappa_smooth A.setting)
  refine (((hd.neg.add ht).add (hτ.mul (hk i))).sub hp).congr ?_
  rintro ⟨t,x⟩ hz
  simp only [derivative_two A hf hz.1]
  exact (CutTrace.rows A.setting).beta _ hz.1 _ i

theorem betaBar_smooth (i : Fin 2) :
    ContDiffOn ℝ ∞ (CutTrace.betaBar A.setting i) D := by
  obtain ⟨hd,ht,hτ,hp⟩ := curvature_row A A.incoming_smooth i
  have hk := A.assumptions.first_smooth (CutTrace.kappa_smooth A.setting)
  refine (((hd.sub ht).add (hτ.mul (hk i))).sub hp).congr ?_
  rintro ⟨t,x⟩ hz
  simp only [derivative_two A A.incoming_smooth hz.1]
  exact (CutTrace.rows A.setting).betaBar _ hz.1 _ i

theorem rho_smooth : ContDiffOn ℝ ∞ A.setting.ρ D :=
  ((CutTrace.gauss_smooth A.setting).neg.add
    (A.assumptions.quadratic_smooth (CutTrace.rows A.setting))).congr
    fun _ hz => (CutTrace.rows A.setting).gauss _ hz.1 _

end Curvature.Optical.Bootstrap.GraphSource
