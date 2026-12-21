import Curvature.Registration.WaveHit.Compose
import Curvature.Registration.WaveHit.Graphs

/-!
# Forgetting the upper face of a closed prefix

For `st:fd217-1:wave-hit`, the inclusion of the cut is used below its
upper time. It is an open comparison there. The inverse carries the
same clock germs and preserves the initial labels and future normals.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b : ℝ} (hb : 0 < b) (hj : Icc 0 b ⊆ J.carrier)

def forget :
    OpenPartialHomeomorph (Cut t (Time.Domain.closedInterval hb)) M := by
  classical
  let K := Time.Domain.closedInterval hb
  let V := t ⁻¹' Iio b
  let U := (Subtype.val : Cut t K → M) ⁻¹' V
  have hm (p : M) (hp : p ∈ V) : t p ∈ K.carrier :=
    ⟨J.nonneg (d.space.slab.values p),le_of_lt hp⟩
  let l (p : M) : Cut t K := if hp : p ∈ V then ⟨p,hm p hp⟩ else
    ⟨F (0,Classical.arbitrary D.M),by
      rw [mem_preimage,d.product.level 0 J.zero]
      exact left_mem_Icc.mpr hb.le⟩
  have he (p : M) (hp : p ∈ V) : (l p).val = p := by simp [l,hp]
  have ho : IsOpen V := isOpen_Iio.preimage d.space.slab.clock.continuous
  refine { toFun := Subtype.val
           invFun := l
           source := U
           target := V
           map_source' := fun _ hp => hp
           map_target' := fun p hp => ?_
           left_inv' := fun p hp => ?_
           right_inv' := he
           open_source := ho.preimage continuous_subtype_val
           open_target := ho
           continuousOn_toFun := continuous_subtype_val.continuousOn
           continuousOn_invFun := ?_ }
  · change (l p).val ∈ V
    rwa [he p hp]
  · exact Subtype.ext (he _ hp)
  · exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (continuous_id.continuousOn.congr fun p hp => he p hp)

theorem forget_source (p : Cut t (Time.Domain.closedInterval hb)) :
    p ∈ (forget d hb).source ↔ t p.val < b := Iff.rfl

theorem forget_target (p : M) : p ∈ (forget d hb).target ↔ t p < b := Iff.rfl

theorem forget_val (p : Cut t (Time.Domain.closedInterval hb)) : forget d hb p = p.val := rfl

theorem forget_match :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hj
    letI := C.charts
    letI := C.manifold
    let U := d.product.restrict (K := K) hj
    Match R I (C.metric g) g (restricted t K) t (fun x => U (0,x)) ι b (forget d hb) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  intro U
  let e := forget d hb
  have hf : ContMDiff R I ∞ e := C.smooth
  have hg (q) (hq : q ∈ e.target) : Germ I R e.symm q :=
    Germ.lift (e.symm.continuousAt hq) (.of_smooth hf C.extensions _)
      (C.invertible _) (.of_smooth contMDiff_id d.space.atlas _)
      ((e.open_target.eventually_mem hq).mono fun _ hz => e.right_inv hz)
  have he (q) (hq : q ∈ e.target) (v : TangentSpace I q) :
      mfderiv R I e (e.symm q) (mfderiv I R e.symm q v) = v :=
    right_deriv hq (hf.mdifferentiable (by simp) _) (hg q hq).diff v
  have hi (x : D.M) : e (U (0,x)) = ι x :=
    (d.product.restrict_val (K := K) hj (left_mem_Icc.mpr hb.le) x).trans (d.initial x)
  have hi' (x : D.M) (hx : ι x ∈ e.target) : e.symm (ι x) = U (0,x) :=
    Subtype.ext ((e.right_inv hx).trans (hi x).symm)
  have hn (p : Cut t K) : mfderiv R I e p (normal R (C.metric g) (restricted t K) p) =
      normal I g t (e p) := C.normal d.space.slab.metric d.space.slab.clock p
  refine ⟨fun _ hp => hp,fun _ hq => hq,⟨e.open_source,hf.contMDiffOn,
    fun p _ => C.extensions p,fun p _ => C.metric_apply g p⟩,
    ⟨e.open_target,fun q hq => (hg q hq).smooth.contMDiffWithinAt,fun q hq => (hg q hq).ext,
      ?_⟩,?_,fun x _ => hi x,?_,hi',?_⟩
  · intro q hq v w
    change g q v w = g (e (e.symm q)) (mfderiv R I e (e.symm q) (mfderiv I R e.symm q v))
      (mfderiv R I e (e.symm q) (mfderiv I R e.symm q w))
    rw [he _ hq,he _ hq,e.right_inv hq]
  · intro p _ v
    exact and_congr_right fun _ => iff_of_eq (congrArg (fun r : ℝ => 0 < r)
      (mfderiv_comp_apply p (d.space.slab.clock.mdifferentiable one_ne_zero (e p))
        (hf.mdifferentiable (by simp) p) v))
  · intro x _
    exact (hn (U (0,x))).trans (congrArg (fun z => (normal I g t z : E)) (hi x))
  · intro x hx
    apply (C.invertible (e.symm (ι x))).injective
    have hh := he (ι x) hx (normal I g t (ι x))
    have hw := hn (e.symm (ι x))
    rw [e.right_inv hx] at hw
    refine hh.trans (hw.symm.trans ?_)
    exact congrArg (mfderiv R I e (e.symm (ι x)))
      (congrArg (fun z => (normal R (C.metric g) (restricted t K) z : TimeCut.Model)) (hi' x hx))

end Curvature.Registration.WaveHit
