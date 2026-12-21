import Curvature.Graph.FirstJets.Basic
import Curvature.Graph.Strip

/-!
# First jets of the extended label paths

Keep the full open time interval of the two flow maps. In
particular, time differentiation at both faces of the closed
strip is an ordinary real derivative. Spatial relabeling by an
end translation is performed in the metric and in the path.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {A : Type*} {B : ℕ → ℝ} {P₀ : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P₀) (α : A) (i : Strip.Index Z) {t : ℝ} {x : X} {p : Slope}

open Einstein.NormalFlow (box)

def P (z : Param) := fderiv ℝ (fun y => Strip.spatial O α i (z.1,y)) z.2

def entry (z : Param) (p : Slope) : Jet :=
  (Strip.matrix O α i (Strip.path O α i z),P O α i z,p)

theorem path_mem_open (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    Strip.path O α i (t,x) ∈ openSlab (2*Z.c.T) := by
  apply Einstein.Iteration.point_mem_openSlab
  constructor <;> linarith [ht.1,ht.2,Z.c.T_mem.1]

theorem matrix_mem (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    Strip.matrix O α i (Strip.path O α i (t,x)) ∈ Einstein.canonicalSet Z.c.C :=
  Einstein.canonicalSet_mono (by linarith [Z.c.lower]) Z.c.C_lambda
    (Z.D.metric_region O.W.Q α (Strip.key Z i) (path_mem_open O α i ht x))

theorem matrix_regular :
    MapsTo (Strip.matrix O α i) (openSlab (2*Z.c.T)) Einstein.regular :=
  fun _ hz => (Z.D.metric_region O.W.Q α (Strip.key Z i) hz).1

theorem metric_on :
    Chart.IsMetricOn (Strip.metric O α i) (openSlab (2*Z.c.T)) :=
  Einstein.isMetricOn (isOpen_openSlab _) (Z.D.metric_smooth O.W.Q α (Strip.key Z i))
    (matrix_regular O α i)

theorem time_hasDerivAt (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    HasDerivAt (fun s => Strip.spatial O α i (s,x))
      (U (Strip.matrix O α i (Strip.path O α i (t,x)))) t := by
  let k := Strip.key Z i
  let a := Z.D.center k
  let F := O.W.Q.patch α (Z.D.patch k)
  have he : Strip.matrix O α i (Strip.path O α i (t,x)) =
      O.W.Q.G α (Z.D.patch k) (point t (F.Y (t,x+a))) := by
    change O.W.Q.G α (Z.D.patch k) (point t (F.Y (t,x+a)-a) + point 0 a) = _
    rw [WaveAtlas.Assignments.point_add,add_zero,sub_add_cancel]
  rw [he]
  exact (F.Y_derivative ht (x+a)).sub_const a

theorem time_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    deriv (fun s => Strip.spatial O α i (s,x)) t =
      U (Strip.matrix O α i (Strip.path O α i (t,x))) :=
  (time_hasDerivAt O α i ht x).deriv

theorem timeVector_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    timeVector (Strip.path O α i) (t,x) =
      V (Strip.matrix O α i (Strip.path O α i (t,x))) := by
  have hn := Einstein.canonicalSet_admissible (zero_lt_one.trans_le Z.c.C_ge)
    (matrix_mem O α i ht x)
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hx : (t,x) ∈ box Z.c.T univ := ⟨ht,trivial⟩
  have h₁ := ((Strip.path_smooth O α i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hh := h₁.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  rw [V_eq hn]
  exact hh.unique (spacetime.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (time_hasDerivAt O α i ht x)))

theorem space_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x v : X) :
    fderiv ℝ (Strip.path O α i) (t,x) (0,v) = point 0 (P O α i (t,x) v) := by
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hx : (t,x) ∈ box Z.c.T univ := ⟨ht,trivial⟩
  have hd := ((Strip.path_smooth O α i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hh := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have hs := (((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  have he := spacetime.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk hs.hasFDerivAt)
  exact DFunLike.congr_fun (hh.unique he) v

theorem P_derivative {z : Param} (hz : z ∈ box Z.c.T univ) :
    P O α i z =
      (fderiv ℝ (Strip.spatial O α i) z).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hs := ((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt
    (ho.mem_nhds hz)).differentiableAt (by simp)
  exact (hs.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

theorem P_smooth : ContDiffOn ℝ ∞ (P O α i) (box Z.c.T univ) := by
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hs := (Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).fderiv_of_isOpen ho
    (m := ∞) (by simp)
  exact (hs.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ X))).congr
    fun _ hz => P_derivative O α i hz

theorem entry_smooth :
    ContDiffOn ℝ ∞ (fun w : Param × Slope => entry O α i w.1 w.2)
      (box Z.c.T univ ×ˢ univ) := by
  have hm : ContDiffOn ℝ ∞ (Strip.matrix O α i ∘ Strip.path O α i)
      (box Z.c.T univ) :=
    (Z.D.metric_smooth O.W.Q α (Strip.key Z i)).comp (Strip.path_smooth O α i)
      (fun z hz => path_mem_open O α i hz.1 z.2)
  exact (hm.comp contDiffOn_fst (fun _ hw => hw.1)).prodMk
    (((P_smooth O α i).comp contDiffOn_fst (fun _ hw => hw.1)).prodMk contDiffOn_snd)

theorem P_inverse_formula (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    (P O α i (t,x)).IsInvertible ∧
    (P O α i (t,x)).inverse =
      fderiv ℝ (fun y => Strip.reverse O α i (t,y)) (Strip.spatial O α i (t,x)) := by
  let f := fun y => Strip.spatial O α i (t,y)
  let g := fun y => Strip.reverse O α i (t,y)
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hm (y : X) : (t,y) ∈ box Z.c.T univ := ⟨ht,trivial⟩
  have hf : DifferentiableAt ℝ f x :=
    (((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt (ho.mem_nhds (hm x))).differentiableAt
      (by simp)).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hg : DifferentiableAt ℝ g (f x) :=
    (((Z.D.Xmap_smooth O.W.Q α (Strip.key Z i)).contDiffAt (ho.mem_nhds (hm (f x)))).differentiableAt
      (by simp)).comp (f x) (hasFDerivAt_prodMk_right t (f x)).differentiableAt
  have hl : g ∘ f = id := funext (Z.D.inverse_forward O.W.Q α (Strip.key Z i) ht)
  have hr : f ∘ g = id := funext (Z.D.forward_inverse O.W.Q α (Strip.key Z i) ht)
  have he := (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hl,fderiv_id] at he
  have hg' : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
    rw [show g (f x) = x from congrFun hl x]
    exact hf.hasFDerivAt
  have he' := (hg'.comp (f x) hg.hasFDerivAt).fderiv
  rw [hr,fderiv_id] at he'
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse he'.symm he.symm,
    ContinuousLinearMap.inverse_eq he'.symm he.symm⟩

theorem P_invertible_open (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    (P O α i (t,x)).IsInvertible := (P_inverse_formula O α i ht x).1

theorem P_invertible (ht : t ∈ Strip.times Z) (x : X) :
    (P O α i (t,x)).IsInvertible := P_invertible_open O α i (Strip.time_flow Z ht) x

theorem P_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖P O α i (t,x)‖ ≤ Z.c.C :=
  (Z.D.bounds O.W.Q α (Strip.key Z i) (Strip.time_flow Z ht) x).2.2.2.2.1.trans
    Z.c.C_maps.2.1

theorem P_inv_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖(P O α i (t,x)).inverse‖ ≤ Z.c.C := by
  rw [(P_inverse_formula O α i (Strip.time_flow Z ht) x).2]
  exact (Z.D.bounds O.W.Q α (Strip.key Z i) (Strip.time_flow Z ht)
    (Strip.spatial O α i (t,x))).2.2.2.2.2.trans Z.c.C_maps.2.1

theorem tangent_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) (k : Fin 3) :
    tangent (Strip.path O α i) (t,x) p k = E (entry O α i (t,x) p) k := by
  rw [tangent,space_eq O α i ht,timeVector_eq O α i ht]
  rfl

theorem induced_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) :
    induced (Strip.metric O α i) (Strip.path O α i) (t,x) p = gram (entry O α i (t,x) p) := by
  simp only [induced,tangent_eq O α i ht]
  rfl

theorem projected_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) :
    projected (Strip.metric O α i) (Strip.path O α i) (t,x) p = W (entry O α i (t,x) p) := by
  simp only [projected,tangential,induced_eq O α i ht,tangent_eq O α i ht,timeVector_eq O α i ht]
  rfl

theorem normal_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) :
    Graph.normal (Strip.metric O α i) (Strip.path O α i) (t,x) p = N (entry O α i (t,x) p) := by
  rw [Graph.normal,projected_eq O α i ht]
  rfl

end Curvature.Graph.FirstJets
