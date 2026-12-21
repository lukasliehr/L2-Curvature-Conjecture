import Curvature.Graph.FirstJets.Paths
import Curvature.Graph.SpatialFlow.Norms

/-!
# The spatial differential and its normalized derivative

The spatial-flow step of Lemma 28.22 (`st:fd030-3:coefficients`).
The normal maps are defined for all labels on the wider open strip.
In particular all smoothness assertions here hold on neighbourhoods
of both faces of the closed strip.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)

def domain : Set Input := Einstein.admissible ×ˢ {Q : EndX | Q.IsInvertible}

theorem domain_open : IsOpen domain :=
  Einstein.isOpen_admissible.prod ContinuousLinearEquiv.isOpen

section Slice
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Param → E} {t : ℝ} {x : X}

def dx (F : Param → E) (z : Param) : X →L[ℝ] E :=
  fderiv ℝ (fun y => F (z.1,y)) z.2

theorem dx_eq (hf : DifferentiableAt ℝ F (t,x)) (v : X) :
    dx F (t,x) v = fderiv ℝ F (t,x) (0,v) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv v

theorem dt_eq (hf : DifferentiableAt ℝ F (t,x)) :
    deriv (fun s => F (s,x)) t = fderiv ℝ F (t,x) (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))).deriv

theorem dx_smooth {s : Set Param} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ F s) :
    ContDiffOn ℝ ∞ (dx F) s := by
  apply contDiffOn_clm_apply.mpr
  intro v
  refine ((hf.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0:ℝ),v)))).congr ?_
  rintro ⟨t,x⟩ hx
  exact dx_eq ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)) v

theorem spatial_slice {s : Set ℝ} (hf : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (ht : t ∈ s) :
    ContDiff ℝ ∞ (fun x => F (t,x)) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)

theorem time_slice {s : Set ℝ} (hf : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (x : X) :
    ContDiffOn ℝ ∞ (fun t => F (t,x)) s :=
  hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,trivial⟩)

end Slice

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

def second := dx (FirstJets.P O α i)

def R (z : Param) : Hessian :=
  (ContinuousLinearMap.compL ℝ X X X (FirstJets.P O α i z).inverse).comp (second O α i z)

def data (z : Param) : Input :=
  (Strip.matrix O α i (Strip.path O α i z),FirstJets.P O α i z)

def Ustar (t : ℝ) (y : X) := U (Strip.matrix O α i (point t y))

theorem open_box (T : ℝ) : IsOpen (Einstein.NormalFlow.box T univ) :=
  isOpen_Ioo.prod isOpen_univ

theorem spatial_smooth : ContDiffOn ℝ ∞ (Strip.spatial O α i) D :=
  Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)

theorem matrix_smooth : ContDiffOn ℝ ∞ (Strip.matrix O α i)
    (Einstein.Iteration.openSlab (2*Z.c.T)) :=
  Z.D.metric_smooth O.W.Q α (Strip.key Z i)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem point_mem (ht : t ∈ J) (y : X) : point t y ∈ Einstein.Iteration.openSlab (2*Z.c.T) := by
  change -(2*Z.c.T) < t ∧ t < 2*Z.c.T
  constructor <;> linarith [ht.1,ht.2,Z.c.T_mem.1]

theorem member (ht : t ∈ J) (y : X) :
    Strip.matrix O α i (point t y) ∈ Einstein.canonicalSet (2*Λ) :=
  Z.D.metric_region O.W.Q α (Strip.key Z i) (point_mem ht y)

theorem admissible (ht : t ∈ J) (y : X) :
    Strip.matrix O α i (point t y) ∈ Einstein.admissible :=
  Einstein.canonicalSet_admissible (by linarith [P.lower]) (member O α i ht y)

theorem data_mem (ht : t ∈ J) (x : X) : data O α i (t,x) ∈ domain :=
  ⟨admissible O α i ht _,FirstJets.P_invertible_open O α i ht x⟩

theorem Ustar_smooth (ht : t ∈ J) : ContDiff ℝ ∞ (Ustar O α i t) := by
  have hh : ContDiff ℝ ∞ (point t) :=
    spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact FirstJets.U_smooth.comp_contDiff
    ((matrix_smooth O α i).comp_contDiff hh (point_mem ht)) (admissible O α i ht)

theorem second_smooth : ContDiffOn ℝ ∞ (second O α i) D :=
  dx_smooth (open_box _) (FirstJets.P_smooth O α i)

theorem R_smooth : ContDiffOn ℝ ∞ (R O α i) D := by
  have hi : ContDiffOn ℝ ∞ (fun z => (FirstJets.P O α i z).inverse) D := by
    refine (open_box _).contDiffOn_iff.mpr fun z hz => ?_
    exact (FirstJets.P_invertible_open O α i hz.1 z.2).contDiffAt_map_inverse.comp z
      ((FirstJets.P_smooth O α i).contDiffAt ((open_box _).mem_nhds hz))
  exact ((ContinuousLinearMap.compL ℝ X X X).contDiff.comp_contDiffOn hi).clm_comp
    (second_smooth O α i)

theorem P_smooth_time (x : X) :
    ContDiffOn ℝ ∞ (fun s => FirstJets.P O α i (s,x)) J :=
  time_slice (FirstJets.P_smooth O α i) x

theorem R_smooth_time (x : X) :
    ContDiffOn ℝ ∞ (fun s => R O α i (s,x)) J :=
  time_slice (R_smooth O α i) x

theorem PR (ht : t ∈ J) (x v w : X) :
    FirstJets.P O α i (t,x) (R O α i (t,x) v w) = second O α i (t,x) v w :=
  (FirstJets.P_invertible_open O α i ht x).self_apply_inverse _

theorem P_zero (x : X) : FirstJets.P O α i (0,x) = ContinuousLinearMap.id ℝ X := by
  have hh : (fun y => Strip.spatial O α i (0,y)) = id :=
    funext (Z.D.zero O.W.Q α (Strip.key Z i))
  change fderiv ℝ (fun y => Strip.spatial O α i (0,y)) x = _
  rw [hh,fderiv_id]

theorem R_zero (x : X) : R O α i (0,x) = 0 := by
  have he : second O α i (0,x) = 0 := by
    change fderiv ℝ (fun y => FirstJets.P O α i (0,y)) x = _
    simp only [P_zero,fderiv_fun_const]
    rfl
  rw [R,he,ContinuousLinearMap.comp_zero]

theorem path_time (ht : t ∈ J) (x : X) :
    HasDerivAt (fun s => Strip.path O α i (s,x))
      (point 1 (U (Strip.matrix O α i (Strip.path O α i (t,x))))) t :=
  spacetime.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' t).prodMk
    (FirstJets.time_hasDerivAt O α i ht x))

end Curvature.Graph.SpatialFlow
