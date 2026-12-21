import Curvature.Graph.FirstJets.Pullback
import Curvature.Graph.FirstJets.Compact
import Curvature.Graph.ExactH.Normal

/-!
# Product bounds on the actual extended labels

The constants are independent of the family member and label.
The initial comparison holds in the enlarged ball charts and
also in the entire end chart by the translated-ball comparison.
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

open scoped Curvature.NormalFoliation
open NormalFoliation (box box_source box_target box_atlas)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

open Matrix

theorem product_bounds (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    Bounds Z.c.C Z.c.a (ν O α i (t,x)) (baseMetric O α i (t,x)) := by
  let c := Labels.label Z.selection i
  have hc : c ∈ maximalAtlas I ∞ Y := Labels.label_atlas Z.selection i
  have hxt : x ∈ c.target := Labels.extended_target Z.selection i hx
  let s : Z.params.interval := ⟨t,Strip.time_mem Z ht⟩
  have hm := Labels.comparison Z.selection (Z.atlas P₀ α).1 i
  have hz : (t,x) ∈ domain Z i := mem_domain i ht hx
  refine ⟨Z.c.C_ge,(O.charts α).lapse (s,c.symm x),
    (block O α i).spatial_invertible hz,fun v => ?_⟩
  have hv := (O.charts α).comparison s (c.symm x) (mfderiv I I c.symm x v)
  have he := hm.bound x ((c.image_source_eq_target).ge hxt) v
  let h₀ := Curvature.Atlas.coefficients c (P₀.g α) x v v
  change Real.exp (-(Z.c.C * |t|)) * h₀ ≤ baseMetric O α i (t,x) v v ∧
    baseMetric O α i (t,x) v v ≤ Real.exp (Z.c.C * |t|) * h₀ at hv
  change Z.c.C⁻¹ * ‖v‖^2 ≤ h₀ ∧ h₀ ≤ Z.c.C * ‖v‖^2 at he
  have hC := zero_lt_one.trans_le Z.c.C_ge
  have ha := mul_le_mul_of_nonneg_left (abs_lt.mpr (Strip.time_mem Z ht)).le hC.le
  have hn := (mul_nonneg (inv_nonneg.mpr hC.le) (sq_nonneg ‖v‖)).trans he.1
  constructor
  · rw [A₀,_root_.mul_inv_rev,← Real.exp_neg,mul_assoc]
    exact (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ha)) he.1
      (by positivity) (Real.exp_pos _).le).trans hv.1
  · rw [A₀,mul_comm Z.c.C (Real.exp _),mul_assoc]
    exact hv.2.trans (mul_le_mul (Real.exp_le_exp.mpr ha) he.2 hn (Real.exp_pos _).le)

theorem time_square (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    Strip.metric O α i (Strip.path O α i (t,x))
        (timeVector (Strip.path O α i) (t,x)) (timeVector (Strip.path O α i) (t,x)) =
      -(ν O α i (t,x)) ^ 2 := by
  have hz : (t,x) ∈ domain Z i := mem_domain i ht hx
  exact ((pullback O α i).metric _ hz (1,0) (1,0)).symm.trans
    ((block O α i).time_time hz)

theorem time_negative (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    Strip.metric O α i (Strip.path O α i (t,x))
        (timeVector (Strip.path O α i) (t,x)) (timeVector (Strip.path O α i) (t,x)) < 0 :=
  (time_square O α i ht hx).trans_lt (neg_neg_of_pos
    (sq_pos_of_pos (product_bounds O α i ht hx).positive))

theorem inverse_time (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    (Strip.matrix O α i (Strip.path O α i (t,x))).val⁻¹ 0 0 = -((ν O α i (t,x)) ^ 2)⁻¹ := by
  let G := Strip.matrix O α i
  let y := Strip.path O α i (t,x)
  have hy : y ∈ openSlab (2*Z.c.T) := Strip.path_mem O α i ht x
  have hr := matrix_regular O α i hy
  have hm : G y ∈ admissible := Einstein.canonicalSet_admissible (zero_lt_one.trans_le Z.c.C_ge)
    (matrix_mem O α i (Strip.time_flow Z ht) x)
  have hcol : (G y).val *ᵥ (Einstein.NormalFlow.gradient G y).ofLp =
      (axis 0 : Einstein.X).ofLp := by
    rw [Einstein.NormalFlow.gradient,Matrix.toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((G y).val.isUnit_iff_isUnit_det.mp hr),
      Matrix.one_mulVec]
  have hpair : Einstein.metric G y (Einstein.NormalFlow.gradient G y) (V (G y)) = 1 := by
    have hs : Einstein.metric G y (Einstein.NormalFlow.gradient G y) (V (G y)) =
        Einstein.metric G y (V (G y)) (Einstein.NormalFlow.gradient G y) :=
      (metric_on O α i).symm _ hy _ _
    rw [hs,Einstein.CanonicalSlab.metric_pair,
      Einstein.CanonicalData.pairing,hcol]
    change (V (G y)).ofLp ⬝ᵥ Pi.single 0 1 = _
    rw [dotProduct_single,mul_one,V_time hm]
  have h := time_square O α i ht hx
  rw [timeVector_eq O α i (Strip.time_flow Z ht)] at h
  change Einstein.metric G y (((G y).val⁻¹ 0 0)⁻¹ • Einstein.NormalFlow.gradient G y)
      (V (G y)) = _ at h
  rw [map_smul (Einstein.metric G y),_root_.smul_apply,smul_eq_mul,hpair,mul_one] at h
  exact inv_injective (by rw [h,inv_neg,inv_inv])

theorem tangent_graph (Z : WaveMap) (z : Param) (p : Slope) (i : Fin 3) :
    tangent Z z p i = fderiv ℝ Z z (p (axis i),axis i) := by
  rw [tangent,timeVector,← map_smul,← map_add]
  simp

theorem entry_gram (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (p : Slope) (j k : Fin 3) :
    gram (entry O α i (t,x) p) j k =
      graphForm (baseMetric O α i (t,x)) (ν O α i (t,x)) p (axis j) (axis k) := by
  have hz := mem_domain i ht hx
  rw [← induced_eq O α i (Strip.time_flow Z ht),induced,Matrix.of_apply,
    tangent_graph,tangent_graph,← (pullback O α i).metric _ hz,graphForm_apply]
  have hh := (block O α i).block _ hz (p (axis j),axis j) (p (axis k),axis k)
  exact hh.trans (by dsimp only; ring)

theorem entry_quadratic (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (p : Slope) (v : X) :
    v.ofLp ⬝ᵥ gram (entry O α i (t,x) p) *ᵥ v.ofLp =
      graphForm (baseMetric O α i (t,x)) (ν O α i (t,x)) p v v := by
  let H := graphForm (baseMetric O α i (t,x)) (ν O α i (t,x)) p
  have he (u : X) : H u u = ∑ j, ∑ k, u j * (H (axis j) (axis k) * u k) := by
    calc
      _ = H (∑ j, u j • axis j) (∑ k, u k • axis k) := by rw [Sobolev.sum_coord_axis]
      _ = _ := by
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  change _ = H v v
  simp only [he,dotProduct,mulVec,entry_gram O α i ht hx p,Finset.mul_sum]
  rfl

theorem gram_bounds (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) (v : X) :
    (gramBound Z.c.C Z.c.a)⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ gram (entry O α i (t,x) p) *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ gram (entry O α i (t,x) p) *ᵥ v.ofLp ≤ gramBound Z.c.C Z.c.a * ‖v‖^2 := by
  rw [entry_quadratic O α i ht hx]
  exact ((product_bounds O α i ht hx).form_bounds hp v).2

theorem induced_pos (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) :
    (induced (Strip.metric O α i) (Strip.path O α i) (t,x) p).PosDef := by
  rw [induced_eq O α i (Strip.time_flow Z ht)]
  exact gram_pos (inv_pos.mpr (gramBound_pos Z.c.C_ge _))
    (fun v => (gram_bounds O α i ht hx hp v).1)

end Curvature.Graph.FirstJets
