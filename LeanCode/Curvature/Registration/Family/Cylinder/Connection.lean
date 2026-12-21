import Curvature.Registration.Family.Cylinder.Basic

/-!
# Transport of the frame derivatives

For Definition 125.5(ii) (`st:fm188-1:family`), differentiate the
coordinate frame equation on the allowed side. The product metric
pullback identifies the Christoffel terms with the same inhomogeneous
second derivative as in the transformation of a tangent vector.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace UnitSlab

variable (R : UnitSlab true) {z : Model}

theorem derivative_pull {O : Set Model} (ho : SpatialCap.slab ⊇ O)
    (hu : UniqueDiffOn ℝ O) (hz : z ∈ O) {X : Model → Model}
    (hX : Bel.ChartSmooth O X) {V : ∀ q : R.M, TangentSpace A q} (hV : SmoothField A V)
    (he : ∀ y ∈ O, R.frame y.1 y.2 (X y) = V (R.Y y)) (u : Model) :
    R.frame z.1 z.2
        (fderivWithin ℝ X O z u + Bel.Region.connection O R.coordMetric z u (X z)) =
      R.C.metric.vectorDerivative V (R.Y z) (R.frame z.1 z.2 u) := by
  obtain ⟨P,hP⟩ := R.patch_at (ho hz)
  have hm := P.metric z.1 (ho hz).1 z.2 (mem_univ _) hP
  obtain ⟨Y,U,hY⟩ := hV (R.Y z) P.a hm.source
  obtain ⟨Z,D,hD,hd,hZ,hx⟩ := hX z hz
  have ha (w : Model) (hw : w ∈ O) (hw' : w ∈ P.W) :
      P.R.f w = extChartAt A P.a (R.Y w) :=
    P.R.agrees w.1 (ho hw).1 w.2 (mem_univ _) (P.sub hw')
  let L := P.W ∩ P.R.f ⁻¹' U
  have hL : IsOpen L :=
    P.pull.smooth.continuousOn.isOpen_inter_preimage P.pull.source.isOpen hY.isOpen
  let S₀ := (O ∩ D) ∩ L
  have hs : S₀ ⊆ (R.J.carrier ×ˢ (chartAt Harmonic.X (0:Harmonic.X)).target) ∩ P.W :=
    fun _ hw => ⟨ho hw.1.1,hw.2.1⟩
  have hz' : z ∈ S₀ :=
    ⟨⟨hz,hd⟩,hP,by rw [mem_preimage,ha z hz hP]; exact hY.mem⟩
  have hpb : Chart.MetricPullbackOn P.R.f P.B P.A S₀ P.W P.U :=
    ⟨P.pull.source,P.pull.target,P.pull.smooth,(hu.inter hD).inter hL,
      hs.trans P.pull.subset,P.pull.mapsTo.mono_left hs,P.pull.dim,fun _ hw => P.pull.metric _ (hs hw)⟩
  have ht (w) (hw : w ∈ S₀) : fderiv ℝ P.R.f w (Z w) = Y (P.R.f w) := by
    have hh := P.metric w.1 (ho hw.1.1).1 w.2 (mem_univ _) hw.2.1
    have H := ha w hw.1.1 hw.2.1
    have hU : extChartAt A P.a (R.Y w) ∈ U := H ▸ (show P.R.f w ∈ U from hw.2.2)
    rw [R.patch_frame P (ho hw.1.1) hw.2.1,hx hw.1,he _ hw.1.1,H,hY.eval hh.source hU]
  have hY' : DifferentiableAt ℝ Y (P.R.f z) := by
    rw [ha z hz hP]
    exact (hY.smooth.contDiffAt (hY.isOpen.mem_nhds hY.mem)).differentiableAt (by simp)
  have ht' := hpb.direction_map ht hz'
    ((hZ.contDiffAt (hD.mem_nhds hd)).differentiableAt (by simp)) hY' u
  have hb : EqOn P.B R.coordMetric (O ∩ P.W) := fun _ h => R.patch_metric P ⟨ho h.1,h.2⟩
  have hΓ : Bel.Region.connection O R.coordMetric z u (X z) =
      Chart.christoffel P.B z u (Z z) := by
    rw [Bel.Region.connection,Bel.ChartSmooth.derivative_eq hu P.pull.source.isOpen
      P.pull.source.smooth hb hz hP,← hb ⟨hz,hP⟩,hx ⟨hz,hd⟩]
    rfl
  apply (chartD_invertible A hm.source).injective
  rw [Bel.ChartSmooth.derivative_eq hu hD hZ hx hz hd,hΓ,← R.patch_frame P (ho hz) hP,ht',
    R.patch_frame P (ho hz) hP,ha z hz hP]
  exact (R.C.metric.toSmoothMetric.vectorDerivative_eval R.C.atlas hV hm hY _).symm

end UnitSlab

namespace Family
variable {K v₀ η M : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    (B : SignedWitness true M η) {ψ : StripCap W B.R}
    (G : FamilyGeometry W F B.R ψ) (hs : F.C' * η ∈ Ioc (0:ℝ) 1)
variable {z : Model}

theorem D_eq (hz : z ∈ (G.capParameters hs).K) (i j : Fin 4) :
    B.R.frame z.1 z.2 ((cylinder B G hs).D i j z) =
      B.R.C.metric.vectorDerivative (B.R.C.e j) (B.R.Y z) (B.R.C.e i (B.R.Y z)) := by
  let C := cylinder B G hs
  let p := G.capParameters hs
  have hh := B.R.derivative_pull p.subset p.unique hz
    (X := C.e j) (C.smooth j) (V := B.R.C.e j) (B.R.C.smooth j)
    (fun _ hw => frame_push B G hs (p.subset hw) _) (C.e i z)
  rw [frame_push B G hs (p.subset hz)] at hh
  exact hh

theorem A_eq (hz : z ∈ (G.capParameters hs).K) (i : Fin 4) :
    (cylinder B G hs).A i z = B.R.C.A i (B.R.Y z) := by
  ext j k
  rw [(cylinder B G hs).entry hz]
  change Connection.sign j * B.R.coordMetric z _ _ = B.R.C.Aform _ _ _ _
  rw [B.R.coordMetric_apply,D_eq B G hs hz,frame_push B G hs ((G.capParameters hs).subset hz),
    B.R.C.Aform_entry]

theorem k_eq (hz : z ∈ (G.capParameters hs).K) (i j : Fin 3) :
    (cylinder B G hs).k i j z = B.R.C.k i j (B.R.Y z) := by
  have he := ((cylinder B G hs).normal_entry hz i.succ j).1
  rw [SpatialCap.Cylinder.k,← he,A_eq B G hs hz]
  change -B.R.C.Aform (B.R.Y z) (B.R.C.e i.succ _) j.succ 0 = _
  rw [B.R.C.Aform_entry,B.R.C.e_zero,Connection.sign_succ,one_mul]
  rfl

end Family
end Curvature.Registration
