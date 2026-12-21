import Curvature.Registration.WaveHit.Inclusion
import Curvature.Registration.WaveHit.Forward

/-!
# Lifting a two-segment hit off the closed cuts

The same label, parameter and waveform are retained on each side.
Both segments are strictly below the upper face, so their entire images
survive the composition of open partial homeomorphisms. This proves
the ambient form needed in `st:fd217-1:wave-hit`.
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
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {a b s : ℝ} {G : Scalar.Target → Chart.Form Scalar.Target}
    {χ : OpenPartialHomeomorph D.M X} {x : D.M}

theorem prefix_patch (hb : 0 < b) (hb₁ : b ≤ 1) (hj : Icc 0 b ⊆ J.carrier)
    (hG : Model G a) (hp : prefixGraphs d hb hj G a χ)
    (hl : ∀ p, t p ∈ Icc 0 b → lapse I g t p ≤ 1) :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hj
    letI := C.charts
    let U := d.product.restrict (K := K) hj
    Nonempty (Patch R (C.metric g) (restricted t K) (fun x => U (0,x)) U G χ b) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hj
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hj
  intro U
  obtain ⟨h,hs,hh⟩ := hp
  refine patch_of_graphs hG hs (fun p => ?_) hb₁ hh
  exact (C.lapse d.space.slab.metric d.space.slab.clock p).trans_le (hl _ p.property)

theorem prefix_integral (hb : 0 < b) (hj : Icc 0 b ⊆ J.carrier) (x : D.M) :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hj
    letI := C.charts
    let U := d.product.restrict (K := K) hj
    (∫ v in Icc (0:ℝ) b, lapse R (C.metric g) (restricted t K) (U (v,x))) =
      ∫ v in Icc (0:ℝ) b, lapse I g t (F (v,x)) := by
  intro K C
  letI := C.charts
  intro U
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  exact (C.lapse d.space.slab.metric d.space.slab.clock (U (v,x))).trans
    (congrArg (lapse I g t) (d.product.restrict_val (K := K) hj hv x))

theorem transfer (hb : 0 < b) (hj : Icc 0 b ⊆ J.carrier) (hj' : Icc 0 b ⊆ J'.carrier) :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hj
    let C' := TimeCut.restrict d'.space (K := K) hj'
    letI := C.charts
    letI := C'.charts
    let U := d.product.restrict (K := K) hj
    let U' := d'.product.restrict (K := K) hj'
    s ∈ Ioo 0 b →
    Hit R R (C.metric g) (C'.metric g') (restricted t K) (restricted t' K)
      (fun z => U (0,z)) (fun z => U' (0,z)) U U' b b s x →
    Hit I I' g g' t t' ι ι' F F' b b s x := by
  intro K C C'
  letI := C.charts
  letI := C'.charts
  letI := C.manifold
  letI := C'.manifold
  intro U U' hs H
  obtain ⟨r,hr,y,e,he,hp,hq,heq⟩ := H
  let i := forget d hb
  let j := forget d' hb
  have hi := forget_match d hb hj
  have hj₁ := forget_match d' hb hj'
  have hu (v) (hv : v ∈ Icc 0 r) : i (U (v,x)) = F (v,x) :=
    d.product.restrict_val (K := K) hj ⟨hv.1,hv.2.trans hr.2.le⟩ x
  have hv (v) (h : v ∈ Icc 0 s) : j (U' (v,y)) = F' (v,y) :=
    d'.product.restrict_val (K := K) hj' ⟨h.1,h.2.trans hs.2.le⟩ y
  have ha (v) (h : v ∈ Icc 0 r) : U (v,x) ∈ i.source :=
    he.source _ (hp v h)
  have hc (v) (h : v ∈ Icc 0 s) : U' (v,y) ∈ j.source :=
    he.target _ (hq v h)
  refine ⟨r,hr,y,i.symm.trans (e.trans j),hi.symm.trans (he.trans hj₁),?_,?_,?_⟩
  · intro v h
    rw [← hu v h]
    have hm : e (U (v,x)) ∈ j.source := he.target _ (e.map_source (hp v h))
    refine ⟨i.map_source (ha v h),?_⟩
    change i.symm (i (U (v,x))) ∈ (e.trans j).source
    rw [i.left_inv (ha v h)]
    exact ⟨hp v h,hm⟩
  · intro v h
    rw [← hv v h]
    have hm : e.symm (U' (v,y)) ∈ i.source := he.source _ (e.map_target (hq v h))
    change j (U' (v,y)) ∈ (e.trans j).target ∧ e.symm (j.symm (j (U' (v,y)))) ∈ i.source
    rw [j.left_inv (hc v h)]
    exact ⟨⟨j.map_source (hc v h),by
      change j.symm (j (U' (v,y))) ∈ e.target
      rw [j.left_inv (hc v h)]
      exact hq v h⟩,hm⟩
  · have hr' := right_mem_Icc.mpr hr.1.le
    change j (e (i.symm (F (r,x)))) = F' (s,y)
    rw [← hu _ hr',i.left_inv (ha _ hr'),heq,hv _ (right_mem_Icc.mpr hs.1.le)]

end Curvature.Registration.WaveHit
