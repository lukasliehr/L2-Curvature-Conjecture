import Curvature.Optical.Hodge.Operators.Block
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Compact cores, closures and massive shifts

Definition `st:hodge:operators`. The two entries of the graph are
classes in area L². The representative identity specifies exactly
the compact smooth domain. The closure and the inverse use the two
conditional hypotheses of this definition.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)

abbrev Area (L : Coordinates) (W : Type*) [NormedAddCommGroup W] := Lp W 2 L.area

def shift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (c : ℂ) : H →ₗ.[ℂ] H :=
  ⟨T.domain, T.toFun + c • T.domain.subtype⟩

theorem shift_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (c : ℂ) (u : T.domain) : shift T c u = T u + c • u.val := rfl

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W) (L : Coordinates)

local notation "H" => Area L W

def coreGraph : Submodule ℂ (H × H) where
  carrier := {z | ∃ u : X → W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    ⇑z.1 =ᵐ[L.area] u ∧ ⇑z.2 =ᵐ[L.area] D.expr L u}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _, ?_⟩
    rw [D.expr_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro z w ⟨u,hu,ku,eu,du⟩ ⟨v,hv,kv,ev,dv⟩
    refine ⟨u+v, hu.add hv, ku.add kv, ?_, ?_⟩
    · exact (Lp.coeFn_add z.1 w.1).trans (eu.add ev)
    · rw [D.expr_add L hu hv]
      exact (Lp.coeFn_add z.2 w.2).trans (du.add dv)
  smul_mem' := by
    rintro c z ⟨u,hu,ku,eu,du⟩
    refine ⟨c • u, contDiff_const.smul hu, ku.smul_left, ?_, ?_⟩
    · exact (Lp.coeFn_smul c z.1).trans (eu.mono fun _ he => congrArg (c • ·) he)
    · rw [D.expr_smul L hu c]
      exact (Lp.coeFn_smul c z.2).trans (du.mono fun _ he => congrArg (c • ·) he)

def core : H →ₗ.[ℂ] H := (D.coreGraph L).toLinearPMap

theorem graph_core : (D.core L).graph = D.coreGraph L := by
  apply Submodule.toLinearPMap_graph_eq
  rintro z ⟨u,hu,_,he,hv⟩ hz
  rw [hz] at he
  have he' : u = 0 := Measure.eq_of_ae_eq (he.symm.trans (Lp.coeFn_zero _ _ _))
    hu.continuous continuous_zero
  rw [he',D.expr_zero] at hv
  exact Lp.ext (hv.trans (Lp.coeFn_zero _ _ _).symm)

theorem mem_graph_core {z w : H} :
    (z,w) ∈ (D.core L).graph ↔ ∃ u : X → W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ⇑z =ᵐ[L.area] u ∧ ⇑w =ᵐ[L.area] D.expr L u := by
  rw [D.graph_core]
  rfl

theorem mem_core {z : H} : z ∈ (D.core L).domain ↔
    ∃ u : X → W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ⇑z =ᵐ[L.area] u := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu,ku,he,_⟩ := (D.mem_graph_core L).mp hw
    exact ⟨u,hu,ku,he⟩
  · rintro ⟨u,hu,ku,he⟩
    have hm : MemLp (D.expr L u) 2 L.area :=
      (D.expr_smooth L hu).continuous.memLp_of_hasCompactSupport (D.expr_compact L ku)
    exact ⟨_,(D.mem_graph_core L).mpr ⟨u,hu,ku,he,hm.coeFn_toLp⟩⟩

theorem dense_core : Dense ((D.core L).domain : Set H) := by
  have hd : Dense {z : H | ∃ u : X → W, ⇑z =ᵐ[L.area] u ∧ HasCompactSupport u ∧ ContDiff ℝ ∞ u} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine hd.mono ?_
  rintro z ⟨u,he,ku,hu⟩
  exact (D.mem_core L).mpr ⟨u,hu,ku,he⟩

def M₀ : H →ₗ.[ℂ] H := shift (D.core L) Complex.I

variable (hc : (D.core L).IsClosable)

def closed (_hc : (D.core L).IsClosable) : H →ₗ.[ℂ] H := (D.core L).closure

theorem graph_closed : (D.closed L hc).graph = (D.coreGraph L).topologicalClosure := by
  rw [← D.graph_core]
  exact hc.graph_closure_eq_closure_graph.symm

def M : H →ₗ.[ℂ] H := shift (D.closed L hc) Complex.I

variable (hb : Function.Bijective (D.M L hc))

def B : H →ₗ[ℂ] H :=
  (D.M L hc).domain.subtype.comp (LinearEquiv.ofBijective (D.M L hc).toFun hb).symm.toLinearMap

theorem M_B (v : H) : (D.B L hc hb v,v) ∈ (D.M L hc).graph := by
  let e := LinearEquiv.ofBijective (D.M L hc).toFun hb
  have h : D.M L hc (e.symm v) = v := e.apply_symm_apply v
  have he := (D.M L hc).mem_graph (e.symm v)
  rw [h] at he
  exact he

theorem B_M (u : (D.M L hc).domain) : D.B L hc hb (D.M L hc u) = u.val :=
  congrArg Subtype.val ((LinearEquiv.ofBijective (D.M L hc).toFun hb).symm_apply_apply u)

end Block
end Curvature.Optical.Massive
