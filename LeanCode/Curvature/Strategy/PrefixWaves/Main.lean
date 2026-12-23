import Curvature.Strategy.PrefixWaves.OpticalOutputs

/-!
# Optical and wave inputs on the selected provisional prefix

Theorem `st:a28-optical-prefix:main`. After the preparation P and `K₀ ≥ 1` the constants are chosen
in the order of the text: the witnesses of the angular cap bounds, `d₀` and `m_ext` of the exterior
lemma, the constants of the broad rows with `h = h₀/2`, those of the face records, of the first
angular estimates and of the traces, those of the alignment lemma, `C_opt`, `K_W` and `η₀`. They
serve every selected datum with `d_* ≤ d₀` and `max(η,β) ≤ η₀`, for all numbers `C_I`, `C_prep`,
`C₀`, M and ε, and every version of the provisional inputs on its product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.PrefixWaves

open Angular (Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open ProductSlab (η₀)
open Provisional
open Strichartz.FixedFace (BandPartition)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Steps 3 and 4 of `st:a28-optical-prefix:main` for one version I of the inputs: the outputs from
the rows, the labels, the optical conclusions on all prefixes and the wave conclusions. The first
condition of the bands is the alignment on `[0,S]`, the second one the trace bound `C_opt η ≤ C_opt`
for the frame Hessian. The comparison of the metrics enters the band estimates only as a proof. -/
theorem InputOutputs.of_prefixes {w : OpticalConstants} {K₀ : ℝ} {P : Choices p} {D : CutoffInput p}
    {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes} {I : Inputs P D hs S d z}
    (hd : w.record.distortion ∈ Icc d 1) (he : D.d.η.toReal ≤ P.inverse.ε)
    (rows : RowControl I w.h K₀ w.bootstrap.broad)
    (labels : ∀ round : (∀ (_ : Sign) (θ : Sphere), AngularBasis θ),
      ∃ (hc : Compared I.toFramed (prefixConstant d)) (K : ℝ) (R : I.Qualitative hc),
        R.round = round ∧ PrefixConclusions R K)
    (prefixes : ∀ (r : ℝ) (hr : r ∈ Ioc 0 S)
      (N : NormalRecord (I.restrict hr) w.record.distortion)
      (R : (I.restrict hr).Qualitative N.comparison), PrefixOutputs w (I.restrict hr) N R)
    (waves : ∀ {K : ℝ}, TailBounds I.transported K → FaceRecords w.record I →
      WaveOutputs I w.wave) : InputOutputs w K₀ I := by
  have hS : S ∈ Ioc 0 S := ⟨I.toFramed.length,le_rfl⟩
  obtain ⟨hc,K,R,-,hP⟩ := labels fun _ θ => Optical.PhaseSlab.planeBasis θ
  obtain ⟨N,R',-⟩ := hP.prefixes w.record.distortion hd S hS
  have O : PrefixOutputs w I N R' := prefixes S hS N R'
  obtain ⟨F,-,hF⟩ := O.optics
  have hW := waves hP.bounds F
  refine ⟨rows,labels,prefixes,hW,fun Kerr hK hN ψ hψ Λ hc' σ => ?_⟩
  have ht := restrictedBounds_mono (hF.traces.restricted le_rfl I.toFramed.length le_rfl)
    (mul_le_of_le_one_right (zero_le_one.trans w.one_linear) z.unit)
  have hb := @band_conclusions _ _ _ _ _ _ _ _ _ _ _ _ F he _ _ _ _ hW.data O.aligned _ ht σ _
    (hN σ) ψ hψ F.normal.comparison
  exact @hb

/-- **Theorem** `st:a28-optical-prefix:main`. For the fixed preparation P with its profiles and
inverse witnesses and for `K₀ ≥ 1` there are constants with the property `Guarantee`. They do not
depend on `C_I` and `C_prep`, which belong to the numbers of the datum. -/
theorem optical_prefix (P : Choices p) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    ∃ w : OpticalConstants, w.Guarantee.{u} P K₀ := by
  obtain ⟨εA,CA,hA⟩ := exists_angularWitness P.toPreparation
  obtain ⟨d₀,hd,m₀,hm,HE⟩ := exterior_outputs.{u} A
  obtain ⟨b,HB⟩ := Selected.broad_rows_bootstrap.{u} P hd hK₀ hA
  obtain ⟨a₁,k,hK,C₀,C₁,C₂,ha₁,⟨h₁,h₂,-,-,h₅⟩,hC₀,hC₁,hC₂,HO⟩ :=
    prefix_optics P P.seed.heat hA hd.1.le hK₀ b.one_broad b.one_sharp
  subst h₁
  obtain ⟨K,C,a₂,hKp,hC,ha₂,-,HA⟩ := record_alignment P k b.one_frame b.one_sharp
  obtain ⟨KW,hKW,HW⟩ := wave_outputs.{u} P k.distortion k.one_lapse
  have hbr : 0 < 4 * b.broad := mul_pos four_pos (zero_lt_one.trans_le b.one_broad)
  have hh : 0 < b.size / 2 := half_pos b.size_mem.1
  have hw : 0 < η₀ KW / KW := div_pos (graphWeight_pos hKW) (zero_lt_one.trans_le hKW)
  let w : OpticalConstants :=
    { record := k
      bootstrap := b
      h := b.size / 2
      threshold := min b.threshold (min a₁ (min a₂ (min P.inverse.ε (min m₀
        (min (b.size / 2 / (4 * b.broad)) (η₀ KW / KW))))))
      wave := KW
      linear := max (max C₀ C) (max (b.frame * (1 + b.broad)) (max b.sharp k.label))
      patch := K
      trace₁ := C₁
      trace₂ := C₂
      distortion_mem := hd
      h_mem := ⟨hh,half_le_self b.size_mem.1.le⟩
      threshold_mem := ⟨lt_min b.threshold_mem.1 (lt_min ha₁ (lt_min ha₂ (lt_min P.inverse.range.1
        (lt_min hm.1 (lt_min (div_pos hh hbr) hw))))),(min_le_left _ _).trans b.threshold_mem.2⟩
      one_wave := hKW
      one_linear := hC₀.trans ((le_max_left _ _).trans (le_max_left _ _))
      one_patch := hKp
      one_trace₁ := hC₁
      one_trace₂ := hC₂
      broad_eq := h₂
      chart_le := hK }
  refine ⟨w,h₅,fun {q} Y hq hη => ?_⟩
  have hη' : max q.η q.β ≤ min b.threshold (min a₁ (min a₂ (min P.inverse.ε (min m₀
    (min (b.size / 2 / (4 * b.broad)) (η₀ KW / KW)))))) := hη
  simp only [le_min_iff] at hη'
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := hη'
  have hl : q.η ≤ max q.η q.β := le_max_left _ _
  have hin : Y.input.d.η.toReal ≤ P.inverse.ε := Y.size_le_η.trans (hl.trans e₄)
  have hsize : 4 * b.broad * q.η ≤ b.size / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hbr).mp (hl.trans e₆)
  have hE := HE Y hq (q.m_le_η.trans (hl.trans e₅))
  obtain ⟨E⟩ := hE.exterior
  have HB' (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :=
    HB Y (w.size_le_one hη) hq E hE.lapse_path round hh w.h_mem.2 (hl.trans e₁) hsize
  refine ⟨hE,⟨Y.inputs (w.size_le_one hη) E hE.lapse_path,rfl⟩,fun I hI => ?_⟩
  have B := HB' fun _ θ => Optical.PhaseSlab.planeBasis θ
  obtain ⟨hc,-⟩ := B.inputs_of I hI
  refine .of_prefixes (w := w) ⟨hq,hd.2⟩ hin
    (row_control (zero_le_one.trans hK₀) (zero_le_one.trans b.one_broad) hsize
      (fun i => (B.rows_of I hI i).1) fun i => (B.rows_of I hI i).2)
    (fun round => (HB' round).inputs_of I hI) (fun r hr N R => ?_)
    fun hT F => HW e₇ Y I hI hin hT rfl rfl F
  have Br := B.prefixes_of I hI hr N R
  have hrow : BroadRows (I.restrict hr) (b.broad * q.η) :=
    broad_rows (hc := N.comparison) R.toLabelCharts fun i =>
      (restrict_rows hc hr ⟨hr.1.le,le_rfl⟩ i).trans_le ((B.rows_of I hI i).2 r ⟨hr.1.le,hr.2⟩)
  obtain ⟨F,hF,O⟩ := HO ((le_max_left C₀ C).trans (le_max_left _ _)) (I.restrict hr) N R
    (hl.trans e₂) hrow fun F hF => by
      subst hF
      exact F.source_primitive Br.sources
  exact .of_records (w := w) h₅ ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hC
    ((le_max_right C₀ C).trans (le_max_left _ _)) Br hF O fun Q hQ => HA F Q (hl.trans e₃) hQ

end Curvature.Strategy.PrefixWaves
