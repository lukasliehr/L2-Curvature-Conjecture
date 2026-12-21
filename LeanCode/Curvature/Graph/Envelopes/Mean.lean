import Curvature.Graph.Envelopes.Slices

/-!
# The exceptional first-order envelope

The time derivative of the first jet along a wave path is a
contraction of its second jet with the path velocity. Use the full
Euclidean lengths before applying the mean value estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_nonneg maximum_continuous)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Sobolev (axis)

section Jet
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Einstein.X → V} {a : ℝ} {z : Einstein.X}

theorem first_smooth (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    ContDiffOn ℝ ∞ (Ambient.jet 1 Q) (openSlab a) :=
  (contDiffOn_piLp 2).mpr fun _ => Ambient.word_smooth hQ _

theorem first_apply (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) (hz : z ∈ openSlab a)
    (i : Fin 4) (w : Ambient.Word 1) :
    fderiv ℝ (Ambient.jet 1 Q) z (axis i) w =
      Ambient.jet 2 Q z (Fin.cons (α := fun _ => Fin 4) i w) := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Ambient.Word 1 => V) w
  have hd := ((first_smooth hQ).contDiffAt ((isOpen_openSlab a).mem_nhds hz)).differentiableAt
    (by simp)
  have he : fderiv ℝ (L ∘ Ambient.jet 1 Q) z (axis i) =
      L (fderiv ℝ (Ambient.jet 1 Q) z (axis i)) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv _
  refine he.symm.trans ?_
  simp only [Ambient.jet,PiLp.toLp_apply,List.ofFn_succ,List.ofFn_zero,Fin.cons_zero,
    Fin.cons_succ,List.map_cons,List.map_nil]
  rfl

theorem first_operator (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) (hz : z ∈ openSlab a) (v : Einstein.X) :
    ‖fderiv ℝ (Ambient.jet 1 Q) z v‖ ≤ ‖Ambient.jet 2 Q z‖ * ‖v‖ := by
  let F := fderiv ℝ (Ambient.jet 1 Q) z
  have he : F v = ∑ i : Fin 4, v i • F (axis i) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul ..
  have hsq : ∑ i : Fin 4, ‖F (axis i)‖^2 = ‖Ambient.jet 2 Q z‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      ← (Fin.consEquiv (fun _ : Fin 2 => Fin 4)).sum_comp,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (PiLp.norm_sq_eq_of_L2 _ _).trans
      (Finset.sum_congr rfl fun w _ => congrArg (fun y : V => ‖y‖^2) (first_apply hQ hz i w))
  change ‖F v‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|)
    (fun i => ‖F (axis i)‖)).trans_eq ?_
  rw [hsq,mul_pow,mul_comm]
  simp only [sq_abs,EuclideanSpace.real_norm_sq_eq]

end Jet

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z)

theorem speed {t : ℝ} (ht : t ∈ Strip.times Z) (x : X) :
    ∃ v, HasDerivAt (fun s => Strip.path O α i (s,x)) v t ∧ ‖v‖ ≤ 1+Z.c.C := by
  let F := Strip.spatial O α i
  have ho : IsOpen (Einstein.NormalFlow.box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hd : DifferentiableAt ℝ F (t,x) :=
    ((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt
      (ho.mem_nhds ⟨Strip.time_flow Z ht,trivial⟩)).differentiableAt (by simp)
  let v := fderiv ℝ F (t,x) (1,0)
  have hv : ‖v‖ ≤ Z.c.C := by
    have hh : ‖fderiv ℝ F (t,x)‖ ≤ Z.c.C := (O.bounds α (Strip.key Z i)
      (Strip.time_extended Z ht) x).2.2.1
    simpa using (fderiv ℝ F (t,x)).le_of_opNorm_le hh ((1:ℝ),(0:X))
  have hs : HasDerivAt (fun s => F (s,x)) v t :=
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))
  refine ⟨point 1 v,spacetime.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk hs),?_⟩
  have he : point 1 v = point 1 0 + point 0 v := by
    ext j
    cases j using Fin.cases <;> simp
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Einstein.spacetime_apply (1,0),Einstein.spacetime_time,Sobolev.norm_axis]
  · have hh := WaveAtlas.Flow.point_difference 0 v 0
    rw [show point 0 0 = 0 by ext j; cases j using Fin.cases <;> simp,sub_zero,sub_zero] at hh
    exact hh.le.trans hv

def initial (x : X) := ‖Ambient.jet 1 (packed O α) (point 0 x)‖

theorem initial_continuous : Continuous (initial O α) :=
  ((Ambient.jet_continuous (packed_smooth O α) 1).comp_continuous
    (spacetime.continuous.comp (continuous_const.prodMk continuous_id))
      (fun x => point_mem_openSlab ⟨neg_lt_zero.mpr Z.c.a_pos,Z.c.a_pos⟩ x)).norm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem first_le (x : X) : maximum O α none 1 x ≤ initial O α x +
    (Strip.width Z * (1+Z.c.C)) * maximum O α none 2 x := by
  let z := fun t => Strip.path O α none (t,x)
  let f := Ambient.jet 1 (packed O α) ∘ z
  have hz (t) (ht : t ∈ Strip.times Z) : z t ∈ openSlab Z.c.a := Strip.time_mem Z ht
  have hb (t) (ht : t ∈ Strip.times Z) :
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ maximum O α none 2 x * (1+Z.c.C) := by
    obtain ⟨v,hv,hv'⟩ := speed O α none ht x
    have hF := ((first_smooth (packed_smooth O α)).contDiffAt
      ((isOpen_openSlab _).mem_nhds (hz t ht))).differentiableAt (by simp)
    have hc := hF.hasFDerivAt.comp_hasDerivAt t hv
    refine ⟨hc.differentiableAt,?_⟩
    rw [hc.deriv]
    refine (first_operator (packed_smooth O α) (hz t ht) v).trans
      (mul_le_mul ?_ hv' (norm_nonneg _) (maximum_nonneg O α none _ _))
    rw [← height_eq O α 2 x ht]
    exact Strip.le_maximum O α none 2 x ht
  obtain ⟨t,ht,he,_⟩ := Strip.attained O α none 1 x
  have he₀ : ‖f 0‖ = initial O α x := by
    change ‖Ambient.jet 1 (packed O α) (point 0 (Z.D.Ymap O.W.Q α none (0,x)))‖ = _
    rw [Z.D.zero]
    rfl
  have h := (convex_Icc (𝕜 := ℝ) (-Strip.width Z) (Strip.width Z)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := maximum O α none 2 x * (1+Z.c.C))
    (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2) (Strip.zero_mem Z) ht
  rw [sub_zero,Real.norm_eq_abs] at h
  rw [he,height_eq O α 1 x ht]
  change ‖f t‖ ≤ _
  refine (norm_le_norm_sub_add (f t) (f 0)).trans ?_
  rw [he₀,add_comm]
  exact add_le_add le_rfl ((h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht)
    (mul_nonneg (maximum_nonneg O α none 2 x) (by linarith [Z.c.C_ge])))).trans_eq (by ring))

end Curvature.Graph.Envelopes
