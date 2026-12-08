# Spike S3: tooltips in PDF

*Result: **viewer-dependent**. The widget tooltip (`/TU`, what pdfcomment's
`\pdftooltip` writes) shows in Evince and not in Edge or Chrome; links work in
all three. Tooltips can be an option, not the affordance a design rests on
([constant-types.md](../constant-types.md), #157). Run on 2026-12-07.*

## Question

A reader of the PDF wants to hover over a constant and see its type, as in
an editor. Does PDF have a hover affordance that the viewers people use will
honour?

## What PDF offers

PDF has no hover for ordinary text. The candidates are annotations:

- **Widget tooltips.** A widget annotation with a `/TU` string and no form
  field. Poppler's source calls it the "de facto" tooltip feature, "used by
  most pdf readers"; Evince added it in 2020 (GNOME merge request 232). This
  is what `\pdftooltip` makes. Form widgets can complicate PDF/A and
  accessibility checks in a camera-ready pipeline.
- **Sticky notes** open on click and put an icon in the text.
- **Alternate text** (`/Alt`, `/ActualText`) is for screen readers, not hover.
- **Links** (`\hyperlink`, `\hypertarget`) are honoured by every viewer and
  survive printing as an index.

## What was built

One page, with three formulas and a two-row index, in pdflatex with
`hyperref` and `pdfcomment`. The first formula wraps each constant in
`\pdftooltip` alone, the second in `\hyperlink` around `\pdftooltip`, the
third in `\hyperlink` alone. Object streams and compression are off so the
annotations can be read in the PDF with `grep`; T1 font encoding is left out
because, on a bare TeX Live, it made pdflatex generate bitmap fonts.

```tex
\documentclass[10pt]{article}
\pdfobjcompresslevel=0 \pdfcompresslevel=0
\usepackage{amsmath,amssymb}
\usepackage{hyperref}
\usepackage{pdfcomment}
\begin{document}
\section*{imprimatur: a tooltip test, December 2026}
Hover over the constants in the two formulas. In a viewer that shows form-field
tooltips, each shows the constant's type as Lean prints it; in one that does
not, nothing happens and the text is unchanged. Also try the link: it goes to
the index below, and the viewer's back button returns.

\medskip
\noindent Tooltip only:
\[ \pdftooltip{\mathrm{IsValue}}{Stlc.IsValue : Tm \textrightarrow{} Prop}\; v \to \neg\, \pdftooltip{\mathrm{Step}}{Stlc.Step : Tm \textrightarrow{} Tm \textrightarrow{} Prop}\; v\; e \]

\noindent Link to the index, with the same tooltip on the link:
\[ \hyperlink{idx:IsValue}{\pdftooltip{\mathrm{IsValue}}{Stlc.IsValue : Tm \textrightarrow{} Prop}}\; v \to \neg\, \hyperlink{idx:Step}{\pdftooltip{\mathrm{Step}}{Stlc.Step : Tm \textrightarrow{} Tm \textrightarrow{} Prop}}\; v\; e \]

\noindent Plain link, no tooltip:
\[ \hyperlink{idx:IsValue}{\mathrm{IsValue}}\; v \to \neg\, \hyperlink{idx:Step}{\mathrm{Step}}\; v\; e \]

\vspace{6cm}
\subsection*{Index of notation}
\begin{tabular}{lll}
\hypertarget{idx:IsValue}{$\mathrm{IsValue}$} & \texttt{Stlc.IsValue} & \texttt{Tm \textrightarrow{} Prop}\\
\hypertarget{idx:Step}{$\mathrm{Step}$} & \texttt{Stlc.Step} & \texttt{Tm \textrightarrow{} Tm \textrightarrow{} Prop}\\
\end{tabular}

\medskip
\noindent Record what you saw: viewer, tooltip shown (yes/no), link works (yes/no).
\end{document}
```

Build with `pdflatex` twice. The PDF has four `/Subtype /Widget` annotations
with `/TU` and four `/Subtype /Link` annotations:

```sh
grep -a -c '/Subtype */Widget' tooltip-test.pdf   # 4
grep -a -c '/Subtype */Link' tooltip-test.pdf     # 4
```

## What was observed

| Viewer | Tooltip on hover | Link to index |
|---|---|---|
| Evince 42.3 (poppler), under WSLg | yes | yes |
| Microsoft Edge (built-in viewer) | no | yes |
| Google Chrome (PDFium) | no | yes |

Not tested: Acrobat (the reference, expected yes), Firefox's pdf.js (a 2020
bug report, "Missing tooltips for PDF annotations", was open at the time of
its filing), macOS Preview (reported weak), Okular (poppler, expected yes).

## What follows

The two browser viewers most readers open a PDF in show nothing on hover, so
a tooltip cannot be the primary affordance. Links and an index work
everywhere. The design in [constant-types.md](../constant-types.md) puts the
type in the index of notation, links every occurrence to its row, and keeps
tooltips behind a package option for the viewers that show them.

## Sources

- Evince merge request 232, "pdf: support 'de facto' tooltip feature":
  <https://gitlab.gnome.org/GNOME/evince/-/merge_requests/232>
- Poppler, `Annot.h`, the `AnnotWidget` comment on `/TU`.
- Mozilla bug 425857 (pdf.js), "Missing tooltips for PDF annotations".
- pdfcomment's README: viewer support varies.
- Adobe community, "Tooltips functional when viewed in Mac Preview app":
  <https://community.adobe.com/t5/acrobat-discussions/tooltips-functional-when-viewed-in-mac-preview-app/td-p/13963654>

## Addendum, 2026-12-08: Acrobat, and a link beside a widget

Tried in Acrobat on Windows with a test page of five lines: a link inside
a tooltip, a tooltip inside a link, one widget carrying both a tooltip and
a GoTo action, a tooltip alone, a link alone. Acrobat shows the tooltip of
the widget-with-action and of the tooltip alone, and follows the jump of
every line but the tooltip alone: beside a link annotation, a widget never
gets the mouse in Acrobat, whichever is on top, so a linked constant showed
no tooltip while an unlinked variable did. The style's `tooltips` option
therefore makes a constant's symbols one annotation, pdfcomment's tooltip
widget with `/A << /S /GoTo /D (lean:constant) >>` added, and no link.
Evince shows the tooltip of every line but the link alone and follows the
jump of every line but the tooltip alone, so the one widget serves both
viewers.
