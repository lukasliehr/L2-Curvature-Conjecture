import Curvature.Graph.Strip.Paths

/-!
# The maximum of each ordered metric jet on the fixed strip

Part 6, `st:fd030-3:strip`. The time interval is closed and lies
inside the open coordinate extensions. The maximum is attained for
every spatial argument and varies continuously with the initial label.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Strip
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Index Z)

def jets (j : ℕ) := WaveAtlas.JetBounds.entries j (matrix O α i)

def height (j : ℕ) (x : X) (t : ℝ) := ‖jets O α i j (path O α i (t,x))‖

def maximum (j : ℕ) (x : X) := sSup (height O α i j x '' times Z)

theorem jets_continuous (j : ℕ) :
    ContinuousOn (jets O α i j) (openSlab (2*Z.c.T)) := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro b
  have hm := Einstein.symmetric_entry (Z.D.metric_smooth O.W.Q α (key Z i)) b.2.1 b.2.2
  exact (Sobolev.directional_contDiffOn (k := 0) (vs := List.ofFn (Sobolev.axis ∘ b.1))
    (isOpen_openSlab _) (hm.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (by simp)).continuousOn

theorem path_mem {t : ℝ} (ht : t ∈ times Z) (x : X) :
    path O α i (t,x) ∈ openSlab (2*Z.c.T) :=
  point_mem_openSlab (by
    have hh := time_flow Z ht
    constructor <;> linarith [hh.1,hh.2,Z.c.T_mem.1]) _

theorem height_continuous (j : ℕ) (x : X) : ContinuousOn (height O α i j x) (times Z) :=
  ((jets_continuous O α i j).comp
    ((path_smooth O α i).continuousOn.comp (continuous_id.prodMk
      (continuous_const (y := x))).continuousOn (fun _ ht => ⟨time_flow Z ht,trivial⟩))
      (fun _ ht => path_mem O α i ht x)).norm

theorem attained (j : ℕ) (x : X) :
    ∃ t ∈ times Z, maximum O α i j x = height O α i j x t ∧
      ∀ s ∈ times Z, height O α i j x s ≤ height O α i j x t :=
  isCompact_Icc.exists_sSup_image_eq_and_ge ⟨0,zero_mem Z⟩ (height_continuous O α i j x)

theorem le_maximum (j : ℕ) (x : X) {t : ℝ} (ht : t ∈ times Z) :
    ‖jets O α i j (path O α i (t,x))‖ ≤ maximum O α i j x := by
  obtain ⟨s,_,he,hb⟩ := attained O α i j x
  exact (hb _ ht).trans_eq he.symm

theorem maximum_nonneg (j : ℕ) (x : X) : 0 ≤ maximum O α i j x :=
  (norm_nonneg _).trans (le_maximum O α i j x (zero_mem Z))

theorem maximum_le {j : ℕ} (hj : 1 ≤ j) (x : X) :
    maximum O α i j x ≤ Z.c.jet B j := by
  obtain ⟨t,ht,he,_⟩ := attained O α i j x
  rw [he]
  exact O.W.high Z.D α (key Z i) hj (time_mem Z ht) _

theorem maximum_continuous (j : ℕ) : Continuous (maximum O α i j) := by
  let f (x : X) (t : times Z) := height O α i j x t.val
  have hK : IsCompact (times Z) := isCompact_Icc
  letI : CompactSpace (times Z) := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (Function.uncurry f) := by
    have h : Continuous (fun p : X × times Z => (p.2.val,p.1)) :=
      (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
    exact ((jets_continuous O α i j).comp_continuous
      ((path_smooth O α i).continuousOn.comp_continuous h
        (fun p => ⟨time_flow Z p.2.property,trivial⟩))
        (fun p => path_mem O α i p.2.property p.1)).norm
  have hs := isCompact_univ.continuous_sSup (f := f) hf
  convert hs using 1
  funext x
  refine congrArg sSup ?_
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,mem_univ _,rfl⟩
  · rintro ⟨t,_,rfl⟩
    exact ⟨t.val,t.property,rfl⟩

end Curvature.Graph.Strip
