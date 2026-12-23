import Curvature.Strategy.Selected.LabelMap
import Curvature.Terminal.WindowBounds.Connection

/-!
# The spacetime connection in the coordinates of a window

For `st:fm198-1:coordinate-curvature`. Let F be a smooth normal product over an interval J, and let
`-n²dt² + g(t)` be the pulled back metric on a compact window `[a,b] × ℝ³` with `[a,b] ⊆ J`. The
connection of this metric with derivatives within the window is the Levi-Civita connection of the
spacetime on pushed vectors, at both caps too. The coordinate fields `∂_i` of a smooth development
are smooth fields of the spacetime, and their derivative along the normal curves is
`(∂_in)T - nk_i^j∂_j`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Chart (Lin christoffel)
open Harmonic (X)
open LowReference
open NormalLapse (Patch)
open Optical.Lapse.Labels (push push_apply ident ident_mem differential_ident_symm
  coefficients_ident fderivWithin_agree)
open Sobolev (axis)
open Temporal (Leaf inclusion ambient)

local notation "S₃" => 𝓘(ℝ,X)

section Product

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × X → M}
    (P : NormalLapse.Product (V := X) I g J t F) {a b : ℝ} {hab : a < b}
    (S : SlabMetric (Time.Domain.closedInterval hab)) (hI : Icc a b ⊆ J.carrier)
    (hn : ∀ z ∈ window a b, S.n z = lapse I g t (F z))
    (hh : ∀ z ∈ window a b, S.h z = NormalLapse.Product.G I g F z.1 z.2)
    {Z : ∀ p : M, TangentSpace I p} {Y : ChartPoint → ChartPoint} {z : ChartPoint}

include P in
/-- The differential of the product map in a chart. -/
theorem push_rep {a : M} (R : NormalLapse.Rep I J F ident a) (hz : z.1 ∈ J.carrier) (hr : z ∈ R.D)
    (u : ChartPoint) : chartD I a (F z) (push I g t F z u) = fderiv ℝ R.f z u := by
  obtain ⟨r,x⟩ := z
  have h₁ := R.time_deriv P hz (mem_univ x) hr
  have h₂ := R.space_deriv P ident_mem hz (mem_univ x) hr u.2
  rw [differential_ident_symm] at h₂
  have hu : u = u.1 • NormalFoliation.time X + NormalFoliation.space u.2 := by
    ext <;> simp [NormalFoliation.time,NormalFoliation.space]
  rw [push_apply,map_add,map_smul]
  conv_rhs => rw [hu,map_add,map_smul]
  exact congrArg₂ (· + ·) (congrArg (u.1 • ·) h₁.symm) h₂.symm

variable (C : Patch I g J t F ident)

include hI hn hh in
omit [IsManifold I ∞ M] in
theorem slab_patch (hz : z ∈ window a b) (hw : z ∈ C.W) : S.metric z = C.B z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [S.metric_apply,C.block.block _ hw,hn z hz,hh z hz,
    show C.n z = lapse I g t (F z) from C.lapse z.1 (hI hz.1) z.2 (mem_univ _) hw,
    show C.h z = NormalLapse.Product.G I g F z.1 z.2 from
      (C.spatial z.1 (hI hz.1) z.2 (mem_univ _) hw).trans (congrFun (coefficients_ident _) z.2)]

include hI hn hh in
omit [IsManifold I ∞ M] in
theorem connection_patch (hz : z ∈ window a b) (hw : z ∈ C.W) : S.Γ z = christoffel C.B z := by
  have hd := fderivWithin_agree (window_unique hab z hz) C.block.isOpen hz hw
    (fun y hy => slab_patch S hI hn hh C hy.1 hy.2)
    ((C.block.ambient.smooth.contDiffAt (C.block.isOpen.mem_nhds hw)).differentiableAt (by simp))
  rw [SlabMetric.Γ,slab_patch S hI hn hh C hz hw]
  exact congrArg (fun L => (ContinuousLinearMap.compL ℝ ChartPoint (Lin ChartPoint ℝ) ChartPoint
    (C.B z).inverse).comp (Chart.koszul L)) hd

include P hI hn hh in
/-- The coordinate derivative of a pulled back field is the derivative with the Levi-Civita
connection of the spacetime. -/
theorem derivative_push (hZ : SmoothField I Z)
    (hY : ∀ y ∈ window a b, push I g t F y (Y y) = Z (F y)) (hz : z ∈ window a b)
    (u : ChartPoint) : push I g t F z (S.cov Y z u) =
      P.metric.toSmoothMetric.vectorDerivative Z (F z) (push I g t F z u) := by
  obtain ⟨C,hw⟩ := P.patch ident_mem (hI hz.1) (mem_univ z.2)
  replace hw : z ∈ C.W := hw
  have hpt (y : ChartPoint) (hy : y ∈ window a b) (hy' : y ∈ C.W) :
      C.R.f y = extChartAt I C.a (F y) := C.R.agrees y.1 (hI hy.1) y.2 (mem_univ _) (C.sub hy')
  have hrep (y : ChartPoint) (hy : y ∈ window a b) (hy' : y ∈ C.W) :
      MetricRepresentative I g C.a (F y) C.A C.U := C.metric y.1 (hI hy.1) y.2 (mem_univ _) hy'
  have hm := hrep z hz hw
  have hp := hpt z hz hw
  have hq : z ∈ (J.carrier ×ˢ (ident : OpenPartialHomeomorph X X).target) ∩ C.W :=
    ⟨⟨hI hz.1,mem_univ _⟩,hw⟩
  obtain ⟨Y',D,hD⟩ := hZ (F z) C.a hm.source
  have hf := C.pull.smooth
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ C.R.f) C.W :=
    hf.fderiv_of_isOpen C.block.isOpen (by simp)
  let N : Set (Lin ChartPoint E) := range ((↑) : (ChartPoint ≃L[ℝ] E) → ChartPoint →L[ℝ] E)
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen
  let W := (C.W ∩ C.R.f ⁻¹' D) ∩ (C.W ∩ fderiv ℝ C.R.f ⁻¹' N)
  have hW : IsOpen W := (hf.continuousOn.isOpen_inter_preimage C.block.isOpen hD.isOpen).inter
    (hdf.continuousOn.isOpen_inter_preimage C.block.isOpen hN)
  have hWz : z ∈ W := by
    refine ⟨⟨hw,?_⟩,hw,C.pull.invertible hq⟩
    rw [mem_preimage,hp]
    exact hD.mem
  let f : ChartPoint → ChartPoint := fun y => (fderiv ℝ C.R.f y).inverse (Y' (C.R.f y))
  have hfz : DifferentiableAt ℝ f z := by
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ C.R.f) z := hdf.contDiffAt (C.block.isOpen.mem_nhds hw)
    have h₂ : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ C.R.f y).inverse) z :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := ∞) hWz.2.2).comp z h₁
    have h₃ : ContDiffAt ℝ ∞ (fun y => Y' (C.R.f y)) z :=
      (hD.smooth.contDiffAt (hD.isOpen.mem_nhds hWz.1.2)).comp z
        (hf.contDiffAt (C.block.isOpen.mem_nhds hw))
    exact (h₂.clm_apply h₃).differentiableAt (by simp)
  have he : EqOn Y f (window a b ∩ W) := by
    intro y hy
    have hyp := hpt y hy.1 hy.2.1.1
    have hyD : extChartAt I C.a (F y) ∈ D := by
      rw [← hyp]
      exact hy.2.1.2
    have h : fderiv ℝ C.R.f y (Y y) = Y' (C.R.f y) := by
      rw [← push_rep P C.R (hI hy.1.1) (C.sub hy.2.1.1),hY y hy.1,hyp]
      exact (hD.eval (hrep y hy.1 hy.2.1.1).source hyD).symm
    exact ((show (fderiv ℝ C.R.f y).IsInvertible from hy.2.2.2).inverse_apply_eq.mpr h.symm).symm
  have H := C.pull.direction_map (Y := f) (Y' := Y')
    (fun y hy => (C.pull.invertible hy).self_apply_inverse _) hq hfz
    ((hD.smooth.contDiffAt (hD.isOpen.mem_nhds hWz.1.2)).differentiableAt (by simp)) u
  rw [← push_rep P C.R (hI hz.1) (C.sub hw) u,hp] at H
  have H' := P.metric.toSmoothMetric.vectorDerivative_eval P.atlas hZ hm hD (push I g t F z u)
  have h := fderivWithin_agree (window_unique hab z hz) hW hz hWz he hfz
  apply (chartD_invertible I hm.source).injective
  rw [H',← H,push_rep P C.R (hI hz.1) (C.sub hw),S.cov_apply,
    connection_patch S hI hn hh C hz hw,he ⟨hz,hWz⟩]
  exact congrArg (fun v => fderiv ℝ C.R.f z (v + _)) (DFunLike.congr_fun h u)

include P in
/-- Every constant field in the coordinates is a smooth field of the spacetime. -/
theorem exists_push (u : ChartPoint) : ∃ Z : ∀ p : M, TangentSpace I p, SmoothField I Z ∧
    ∀ z : ChartPoint, z.1 ∈ J.carrier → push I g t F z u = Z (F z) := by
  let e₀ := P.embedding.toHomeomorphOfSurjective P.onto
  let c (p : M) : ChartPoint := ((e₀.symm p).1,(e₀.symm p).2)
  have hc (z : ChartPoint) (hz : z.1 ∈ J.carrier) : c (F z) = z := by
    have h : e₀.symm (F z) = (⟨z.1,hz⟩,z.2) := e₀.symm_apply_apply (⟨z.1,hz⟩,z.2)
    simp only [c,h]
  let Z (p : M) : TangentSpace I p := (push I g t F (c p) u : E)
  have hZ (z : ChartPoint) (hz : z.1 ∈ J.carrier) : push I g t F z u = Z (F z) := by
    have h (y : ChartPoint) (h : y = z) : (push I g t F z u : E) = push I g t F y u := by rw [h]
    exact h _ (hc z hz)
  refine ⟨Z,?_,hZ⟩
  intro p a hp
  obtain ⟨⟨r,x⟩,rfl⟩ := P.onto p
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r r.property x (mem_univ x) a hp
  replace hR : ((r:ℝ),x) ∈ R.D := hR
  have hi := R.invertible ((r:ℝ),x) ⟨⟨r.property,mem_univ x⟩,hR⟩
  have hdim : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [P.dimension,finrank_prod,finrank_self,P.spatial]
  let L := LinearEquiv.ofBijective (fderiv ℝ R.f ((r:ℝ),x)).toLinearMap hi.bijective
  obtain ⟨e,hf,hze,hs,-,hinv⟩ := smoothLocalInverse_of_linearEquiv R.isOpen hR R.smooth
    (by simp) (L := L) rfl
  have hq : IsOpen {q : J × X | ((q.1:ℝ),q.2) ∈ e.source} :=
    e.open_source.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let O : Set M := (fun q : J × X => F (q.1,q.2)) '' {q | ((q.1:ℝ),q.2) ∈ e.source}
  obtain ⟨W,hW,hWO⟩ := Optical.Lapse.Labels.chart_open (I := I) (e₀.isOpenMap _ hq : IsOpen O) a
  have hv : R.f ((r:ℝ),x) = extChartAt I a (F (r,x)) := R.agrees r r.property x (mem_univ x) hR
  refine ⟨fun w => fderiv ℝ R.f (e.symm w) u,e.target ∩ W,e.open_target.inter hW,⟨?_,?_⟩,?_,?_⟩
  · have h₁ := e.map_source hze
    rwa [hf,hv] at h₁
  · exact (hWO _ hp).mpr ⟨(r,x),hze,rfl⟩
  · exact ((R.smooth.fderiv_of_isOpen R.isOpen (m := ∞) (by simp)).comp
      (hinv.mono inter_subset_left) fun y hy => hs (e.map_target hy.1)).clm_apply contDiffOn_const
  · rintro w ⟨hw,-,hw'⟩
    obtain ⟨p',hp',rfl⟩ := (extChartAt I a).surjOn hw
    obtain ⟨⟨r',x'⟩,hq',rfl⟩ := (hWO _ hp').mp hw'
    have hq'' : ((r':ℝ),x') ∈ e.source := hq'
    have h₁ : extChartAt I a (F (r',x')) = e ((r':ℝ),x') := by
      rw [hf]
      exact (R.agrees r' r'.property x' (mem_univ x') (hs hq'')).symm
    change fderiv ℝ R.f (e.symm (extChartAt I a (F (r',x')))) u = _
    rw [vectorEntry_apply hp',h₁,e.left_inv hq'']
    exact (push_rep P R r'.property (hs hq'') u).symm.trans
      (congrArg (chartD I a (F (r',x'))) (hZ (r',x') r'.property))

end Product

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X} {a b Λ ν : ℝ}
    (W : CoordinateWindow d x a b Λ ν) {z : ChartPoint}

/-- The connection of the window is the Levi-Civita connection of the spacetime. -/
theorem CoordinateWindow.connection_push (hd : d.Smooth) {Z : ∀ p : M, TangentSpace I p}
    {Y : ChartPoint → ChartPoint} (hZ : SmoothField I Z)
    (hY : ∀ y ∈ window a b, push I h t (coordinateProduct F x) y (Y y) =
      Z (coordinateProduct F x y)) (hz : z ∈ window a b) (u : ChartPoint) :
    push I h t (coordinateProduct F x) z (W.slab.cov Y z u) =
      d.space.slab.metric.toSmoothMetric.vectorDerivative Z (coordinateProduct F x z)
        (push I h t (coordinateProduct F x) z u) := by
  refine derivative_push ((d.smooth_product hd).2.1.relabel x.symm) W.slab W.subset
    (fun _ _ => rfl) (fun z hz => ?_) hZ hY hz u
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    metric_leaf (d := d) (x := x) ⟨z.1,W.subset hz.1⟩ z.2 u v

include W in
/-- **Lemma** `st:fm198-1:coordinate-curvature`, the derivative of the coordinate fields along the
normal curves with the Levi-Civita connection of the spacetime. There are smooth fields `∂₁,∂₂,∂₃`
with the values `dX_s(e_i)`, and `𝐃_{∂_t}∂_i = (∂_in)T - nk_i^j∂_j`, where `∂_t = nT` and
`k_i^j = k_im g^{mj}`. -/
theorem CoordinateWindow.normal_derivative (hd : d.Smooth) :
    ∃ Z : Fin 3 → ∀ p : M, TangentSpace I p, (∀ i, SmoothField I (Z i)) ∧
      (∀ i, ∀ s ∈ J.carrier, ∀ y : X, Z i (F (s,x.symm y)) =
        mfderiv S₃ I (fun y => F (s,x.symm y)) y (axis i)) ∧
      ∀ s ∈ Icc a b, ∀ (y : X) (i : Fin 3),
        d.space.slab.metric.toSmoothMetric.vectorDerivative (Z i) (F (s,x.symm y))
            (normalVelocity I h t (F (s,x.symm y))) =
          fderiv ℝ (LowReference.chartLapse I h t F x s) y (axis i) •
              normal I h t (F (s,x.symm y)) -
            LowReference.chartLapse I h t F x s y • ∑ j,
              (∑ m, components (LowReference.chartSecond d x s) y i m *
                (components (LowReference.chartMetric d x s) y)⁻¹ m j) •
                  Z j (F (s,x.symm y)) := by
  have P := (d.smooth_product hd).2.1.relabel x.symm
  choose Z hs hZ using fun i : Fin 3 => exists_push P ((0:ℝ),axis i)
  have hv (i : Fin 3) (s : ℝ) (hs : s ∈ J.carrier) (y : X) : Z i (F (s,x.symm y)) =
      mfderiv S₃ I (fun y => F (s,x.symm y)) y (axis i) := by
    refine (hZ i (s,y) hs).symm.trans ?_
    rw [push_apply,zero_smul,zero_add]
    rfl
  refine ⟨Z,hs,hv,fun s hs' y i => ?_⟩
  have hz : (s,y) ∈ window a b := ⟨hs',mem_univ _⟩
  have h₁ := W.connection_push hd (hs i) (Y := fun _ => ((0:ℝ),axis i))
    (fun y hy => hZ i y (W.subset hy.1)) hz (1,0)
  rw [W.time_derivative hz hd i,map_sub,map_smul,map_smul,map_sum,W.slab_normal hz,
    push_apply _ (1,0),one_smul,map_zero,add_zero] at h₁
  refine h₁.symm.trans (congrArg₂ (· - ·) rfl (congrArg (_ • ·)
    (Finset.sum_congr rfl fun j _ => ?_)))
  rw [map_smul]
  exact congrArg (_ • ·) (hZ j (s,y) (W.subset hs'))

end Development

end Curvature.Terminal.WindowBounds
