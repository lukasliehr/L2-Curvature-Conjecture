import Curvature.LowReference.Development.FramedCut
import Curvature.Terminal.CrossingFields.OldFrame
import Curvature.Terminal.CrossingFields.OldPhases
import Curvature.Terminal.ReferenceBuffer.Frame

/-!
# Uniform crossing widths for the frame and the phases

Lemma `st:fd198-2:crossing-fields`. Fix a prepared datum, `b,Δ > 0`, a coefficient record on
`[0,b+Δ]` and `C_Φ ≥ 1`. Put `θ = η₀(C_S,K,2(2 + C_S^{3/2})) > 0`. There are `ρ ∈ (0,min(1/2,Δ)]`
and `C' ≥ 1`, chosen from these data, such that every old adapted Coulomb frame with signed phases
on `[0,T)`, `0 < T ≤ min(b,1)`, with the prepared initial phases, with the chart comparison `C_Φ`,
with framed covers and with (B3) and (B4) at most m on all positive compact prefixes, `√2 m ≤ θ`,
extends to `[0,T+ρ]` with a framed cover and the chart comparison `C'`. One interval of the cover is
`[s,T+ρ]` with `s < T`. The old norms enter only by (B3) and the first two terms of (B4).
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.CrossingFields

open Bel (ChartPoint)
open Coulomb.Buffer (transportCost)
open Coulomb.Overlap (crossingConstant_pos crossingTolerance tolerance_pos)
open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (comparisonPrefix phasePrefix)
open NormalLapse.Product (G)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Family Sign bilinear signed)
open ReferenceBuffer (components_bilinear label_fields phasesOf phasesOf_comparison
  record_coefficients)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Strategy.Provisional (PhasePair cut)
open Temporal (Leaf)
open TimeCut (leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4

/-- **The old product.** An adapted Coulomb frame e and two signed phases `u_σ` on `[0,T)` over the
normal product P. On every positive compact prefix `[0,r]`, `r < T`, they are a smooth framed
product with the lapse and the metric of P, with a framed cover, with smooth signed phases of chart
comparison C and with (B3) and (B4) at most m for the independent lowered entries. -/
def OldProduct {c : ℝ} {hc : 0 < c} (P : SlabMetric (Time.Domain.closedInterval hc)) (T : ℝ)
    (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (u : Sign → Family) (C m : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 T, ∃ (B : Framed r) (Q : PhasePair B), IsPrefix P e B ∧
    (∀ σ, ∀ t ∈ Icc 0 r, ∀ x θ, Q.u σ (t,x,θ) = u σ (t,x,θ)) ∧ Nonempty (FramedCover B) ∧
      ChartComparison Q C ∧ B.ConnectionBounds m

/-- **The widths.** The number ρ is `½ min(h/2,Δ/2,c,1/2)` with `h = min(Δ,1,log 2/C,θ/C)`. It is
chosen before b and T. For `s = max(0,T-h/2)` and `v = s+h` one has `0 ≤ s < T < T+ρ < v ≤ b+Δ`. -/
theorem exists_widths {Δ C θ c : ℝ} (hΔ : 0 < Δ) (hC : 0 < C) (hθ : 0 < θ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min (1/2) Δ ∧ ∀ b T : ℝ, 0 < T → T ≤ b →
      ρ ≤ min ((b + Δ - T)/2) c ∧ ∃ s v : ℝ, 0 ≤ s ∧ s < T ∧ T + ρ < v ∧ v ≤ b + Δ ∧
        C * (v - s) ≤ min (Real.log 2) θ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let h := min (min Δ 1) (min (Real.log 2/C) (θ/C))
  have hh : 0 < h := lt_min (lt_min hΔ one_pos) (lt_min (div_pos hl hC) (div_pos hθ hC))
  have h₁ : h ≤ Δ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : h ≤ Real.log 2/C := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : h ≤ θ/C := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := 1/2 * min (min (h/2) (Δ/2)) (min c (1/2))
  have r₁ : ρ ≤ 1/2 * (h/2) :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) one_half_pos.le
  have r₂ : ρ ≤ 1/2 * (Δ/2) :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) one_half_pos.le
  have r₃ : ρ ≤ 1/2 * c :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) one_half_pos.le
  have r₄ : ρ ≤ 1/2 * (1/2) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) one_half_pos.le
  have hρ : 0 < ρ := mul_pos one_half_pos (lt_min (lt_min (half_pos hh) (half_pos hΔ))
    (lt_min hc one_half_pos))
  refine ⟨ρ,hρ,le_min (by linarith) (by linarith),fun b T hT hb =>
    ⟨le_min (by linarith) (by linarith),max 0 (T - h/2),max 0 (T - h/2) + h,le_max_left _ _,
      max_lt hT (by linarith),?_,?_,?_⟩⟩
  · linarith [le_max_right 0 (T - h/2)]
  · linarith [max_le hT.le (sub_le_self T (half_pos hh).le)]
  · rw [add_sub_cancel_left,mul_comm]
    exact le_min ((le_div_iff₀ hC).mp h₂) ((le_div_iff₀ hC).mp h₃)

section Labels

universe v

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} (D : PreparedInput P) {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : X → M} {F : ℝ × X → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D.space.datum I J h t ι F} {b Δ : ℝ} {w : WindowConstants}

/-- **The crossing widths in the labels.** The product over `[0,T+ρ]` has the lapse and the metric
of the record in the labels. -/
theorem crossing_product (hΔ : 0 < Δ) (W : CoefficientWindow D.coordinates d 0 (b + Δ) w)
    {Cφ : ℝ} (hφ : 1 ≤ Cφ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min (1/2) Δ ∧ ∃ C' : ℝ, 1 ≤ C' ∧
      ∀ T ∈ Ioc 0 b, ∀ (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (u : Sign → Family) (m : ℝ),
        √2 * m ≤ crossingTolerance w.C_S w.K → OldProduct W.slab T e u Cφ m →
        (∀ σ x θ, u σ (0,x,θ) = D.phase σ (x,θ)) →
        ∃ (B : Framed (T + ρ)) (Q : PhasePair B) (k : FramedCover B),
          B.n = W.slab.n ∧ B.g = W.slab.h ∧ ChartComparison Q C' ∧
          (∀ z : ChartPoint, z.1 ∈ Ico 0 T → B.frame z = e z) ∧
          (∀ σ, ∀ t ∈ Ico 0 T, ∀ x θ, Q.u σ (t,x,θ) = u σ (t,x,θ)) ∧
          ∃ s, 0 ≤ s ∧ s < T ∧ ∃ F φ, k.HasInterval s (T + ρ) F φ := by
  obtain ⟨B₁,B₂,hc⟩ := record_coefficients W
  obtain ⟨c,hc₀,C',hC',hv⟩ := (NormalData.signed_continuation (D.normalBounds hc)).2 Cφ hφ
  have hθ : 0 < crossingTolerance w.C_S w.K :=
    tolerance_pos w.one_le_S (crossingConstant_pos w.one_le_S)
  have hC : 0 < transportCost w.C_S w.H := by
    have h₁ : 0 < 1 + w.C_S := by linarith [w.one_le_S]
    have h₂ : 0 < 1 + w.H := by linarith [w.nonneg]
    unfold transportCost
    positivity
  obtain ⟨ρ,hρ,hρ',hw⟩ := exists_widths hΔ hC hθ hc₀
  refine ⟨ρ,hρ,hρ',C',hC',fun T hT e u m hm old h₀ => ?_⟩
  obtain ⟨hρc,s,v,hs,hsT,hTv,hvb,hh⟩ := hw b T hT.1 hT.2
  have hTb : T < b + Δ := by linarith [hT.2]
  -- the frame
  obtain ⟨B,k,hn,hg,hB,F₁,φ₁,j,h₁,h₂,h₃,h₄⟩ := crossing_frame W
    (fun r hr => by
      obtain ⟨B,Q,H,-,hk,-⟩ := old r hr
      exact ⟨B,H.lapse,H.metric,H.frame,hk⟩) hs hsT ((lt_add_of_pos_right T hρ).trans hTv) hvb
    (fun r hr => by
      obtain ⟨B,Q,H,-,-,-,hb⟩ := old r hr
      exact ⟨B,H,hb⟩) hm hh
  have hu : T + ρ ∈ Ioc 0 v := ⟨add_pos hT.1 hρ,hTv.le⟩
  obtain ⟨i,i₁,i₂,i₃,i₄⟩ := k.restrict_retains hu j (by linarith)
  -- the phases
  have hm' (z : ChartPoint) (v w : X) :
      W.slab.h z v w = bilinear ((D.normalData hc).g z) v w :=
    (components_bilinear _ z.2 v w).symm
  have hp := old_phases (D := D.normalData hc) (u := u) (C := Cφ) (T := T) ⟨hT.1,hTb.le⟩
    (fun r hr => by
      obtain ⟨B,Q,H,hQ,-,hC,-⟩ := old r hr
      exact ⟨B,Q,fun z hz => H.lapse hz,fun z hz v w => by rw [H.metric hz]; exact hm' z v w,
        hQ,hC⟩) fun σ x θ => by
      refine (h₀ σ x θ).trans ?_
      change _ = signed (signed _ NormalData.plus) σ _
      rw [NormalData.signed_plus]
      rfl
  obtain ⟨-,hv⟩ := hv (D.normalData hc) T ⟨hT.1,hTb⟩
  obtain ⟨y,hy,hyu⟩ := hv u hp
  have hS : T + ρ ≤ T + min ((b + Δ - T)/2) c := (add_le_add_iff_left T).mpr hρc
  have hn' : ∀ z ∈ slab (T + ρ), (cut B hu).n z = (D.normalData hc).n z :=
    fun z _ => congrFun hn z
  have hg' : ∀ z ∈ slab (T + ρ), ∀ v w,
      (cut B hu).g z v w = bilinear ((D.normalData hc).g z) v w := fun z _ v w => by
    rw [← hm' z v w,← hg]
    rfl
  refine ⟨cut B hu,phasesOf hy hS (cut B hu) hn' hg',k.restrict hu,hn,hg,
    phasesOf_comparison hy hS (cut B hu) hn' hg',hB,hyu,s,hs,hsT,_,_,i,i₁.trans h₁,?_,rfl,rfl⟩
  rw [i₂,h₂,min_eq_right hTv.le]

end Labels

section Spacetime

universe u

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q}

section Record

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} {c : WindowConstants}

/-- The product of a record over the whole interval is the product of the development in its
labels. -/
theorem record_labels (W : CoefficientWindow (H.initialCoordinates hb) d 0 a c) :
    W.slab = labelMetric d W.smooth := by
  have key : ∀ S S' : SlabMetric (Time.Domain.closedInterval ha), S.n = S'.n → S.h = S'.h →
      S = S' := by
    rintro ⟨n,h,_,_,_,_,_⟩ ⟨n',h',_,_,_,_,_⟩ (rfl : n = n') (rfl : h = h')
    rfl
  exact key _ _ (funext fun z => (label_fields W z).1) (funext fun z => (label_fields W z).2)

end Record

/-- The end of the new interval lies in the window. -/
theorem end_mem {b Δ T ρ : ℝ} (hT : T ∈ Ioc 0 (min b 1)) (hρ : ρ ∈ Ioc 0 (min (1/2) Δ)) :
    T + ρ ∈ Ioc 0 (b + Δ) :=
  ⟨add_pos hT.1 hρ.1,add_le_add (hT.2.trans (min_le_left _ _)) (hρ.2.trans (min_le_right _ _))⟩

/-- **Lemma** `st:fd198-2:crossing-fields`. The threshold is `θ = η₀(C_S,K,2(2 + C_S^{3/2}))`. The
width ρ and the constant `C'` are chosen from the datum, b, Δ, the record and `C_Φ`, before T, the
old frame e, the old phases u and m. The new product is the admissible cut of the development at
`T+ρ`, and it has the lapse and the leaf metrics of the development in the same labels. -/
theorem crossing_fields (D : PreparedInput P) {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval (add_pos hb hΔ),
      ChartedSpace X (Leaf (interval (add_pos hb hΔ)).toDomain t s)]
    [∀ s : interval (add_pos hb hΔ),
      IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval (add_pos hb hΔ)).toDomain t s)]
    {ι : X → M} {F : ℝ × X → M}
    {d : Development D.space.datum (𝓡∂ 4) (interval (add_pos hb hΔ)) g t ι F}
    {w : WindowConstants} (W : CoefficientWindow D.coordinates d 0 (b + Δ) w) {Cφ : ℝ}
    (hφ : 1 ≤ Cφ) :
    0 < crossingTolerance w.C_S w.K ∧ ∃ (ρ : ℝ) (hρ : ρ ∈ Ioc 0 (min (1/2) Δ)) (C' : ℝ), 1 ≤ C' ∧
      ∀ (T : ℝ) (hT : T ∈ Ioc 0 (min b 1)) (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint)
        (u : Sign → Family) (m : ℝ), 0 ≤ m → √2 * m ≤ crossingTolerance w.C_S w.K →
        OldProduct (labelMetric d W.smooth) T e u Cφ m →
        (∀ σ x θ, u σ (0,x,θ) = D.phase σ (x,θ)) →
        let hu : T + ρ ∈ Ioc 0 (b + Δ) := end_mem hT hρ
        let hK : (interval hu.1).carrier ⊆ (interval (add_pos hb hΔ)).carrier :=
          Icc_subset_Icc_right hu.2
        let C := TimeCut.restrict d.space (K := (interval hu.1).toDomain) hK
        letI := C.charts
        letI := C.manifold
        letI := leafCharts (t := t) (K := (interval hu.1).toDomain)
          (J := (interval (add_pos hb hΔ)).toDomain) hK
        letI := leafManifold (t := t) (K := (interval hu.1).toDomain)
          (J := (interval (add_pos hb hΔ)).toDomain) hK
        ∃ (R : FramedDevelopment hu.1 (d.restrict (K := interval hu.1) hK))
          (Q : PhasePair R.product), ChartComparison Q C' ∧
          (∀ z ∈ slab (T + ρ), R.product.n z = lapse A₄ g t (F z) ∧
            R.product.g z = G A₄ g F z.1 z.2) ∧
          (∀ z : ChartPoint, z.1 ∈ Ico 0 T → R.product.frame z = e z) ∧
          (∀ σ, ∀ t ∈ Ico 0 T, ∀ x θ, Q.u σ (t,x,θ) = u σ (t,x,θ)) ∧
          ∃ s, 0 ≤ s ∧ s < T ∧ ∃ F φ, R.cover.HasInterval s (T + ρ) F φ := by
  obtain ⟨ρ,h₀,hρ,C',hC',h⟩ := crossing_product D hΔ W hφ
  refine ⟨tolerance_pos w.one_le_S (crossingConstant_pos w.one_le_S),ρ,⟨h₀,hρ⟩,C',hC',
    fun T hT e u m _ hm old hu₀ => ?_⟩
  intro hu hK C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval hu.1).toDomain)
    (J := (interval (add_pos hb hΔ)).toDomain) hK
  letI := leafManifold (t := t) (K := (interval hu.1).toDomain)
    (J := (interval (add_pos hb hΔ)).toDomain) hK
  have hW : W.slab = labelMetric d W.smooth := record_labels W
  rw [← hW] at old
  obtain ⟨B,Q,k,hn,hg,hQ,hB,hy,s,hs,hsT,F₁,φ₁,j,h₁,h₂,h₃,h₄⟩ :=
    h T ⟨hT.1,hT.2.trans (min_le_left _ _)⟩ e u m hm old hu₀
  rw [hW] at hn hg
  obtain ⟨R,hR,-,hj⟩ := cut_development (hd := W.smooth) W.admissible hu
    (fun z _ => congrFun hn z) (fun z _ => congrFun hg z) k
  have p : Prefix B R.product := ⟨le_rfl,fun z hz => (hR z hz).1,fun z hz => (hR z hz).2.1,
    fun μ z hz => congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => b μ) (hR z hz).2.2⟩
  obtain ⟨i,i₁,i₂,i₃,i₄⟩ := hj j
  refine ⟨R,phasePrefix p Q,comparisonPrefix p hQ,fun z hz => ?_,fun z hz => ?_,hy,s,hs,hsT,F₁,φ₁,
    i,i₁.trans h₁,i₂.trans h₂,i₃.trans h₃,i₄.trans h₄⟩
  · exact ⟨(hR z hz).1.trans (congrFun hn z),(hR z hz).2.1.trans (congrFun hg z)⟩
  · exact (hR z ⟨⟨hz.1,(hz.2.trans (lt_add_of_pos_right T h₀)).le⟩,mem_univ _⟩).2.2.trans (hB z hz)

end Spacetime

end Curvature.Terminal.CrossingFields
