Structured Metadata
===================

Lace uses **structured metadata** to encode machine-readable information within Markdown documents.
This chapter describes the format for structured metadata, which is used in package configuration, document relationship declarations, and other contexts throughout the Lace system.

> **Deferred design**
>
> Additional structured-metadata conventions may be defined as the system
> matures. Those additions are not yet specified; the rules stated in this
> chapter remain normative in the meantime.

Where Metadata Appears
----------------------

A section may include structured metadata in the form of a bullet list immediately following its heading.
This list is parsed as a **record** (see below) and defines the metadata for that section.

### Metadata Sections

A subsection whose heading uses strong emphasis for its title (e.g., `## **Dependencies**`) is treated as an additional entry in the parent section's metadata record.
The bold text is the key, and the section body provides the value.

This means the following two forms are equivalent:

Form A (inline record entry):

```markdown
# My Package
- **Version**: 1.0.0
- **Dependencies**:
  - [some-package](https://example.com) >= 3.0
```

Form B (metadata section):

```markdown
# My Package
- **Version**: 1.0.0

## **Dependencies**

- [some-package](https://example.com) >= 3.0
```

The section form is useful when the value is large or when the author wants to include explanatory prose alongside the data.
For metadata keys whose values are lists, dictionaries, or records, the Lace toolset extracts structured data from bullet lists within the metadata section; other content (prose paragraphs, etc.) is treated as informative.

Values
------

### Simple Values

A simple metadata value is either:

* A sequence of span-level Markdown (text, links, code spans, emphasis, etc.)
* A single Markdown paragraph, block quote, or code block

### Composite Values

A composite metadata value is an **array**, **dictionary**, or **record**:

* An **array** is a bullet list where each item is a metadata value.
* A **dictionary** is a bullet list where each item has the form `KEY: VALUE` or `KEY:` followed by a block-level value. Dictionary keys are plain text or inline code spans.
* A **record** is a bullet list where each item has the form `**KEY**: VALUE` or `**KEY**:` followed by a block-level value. Record keys use bold text or inline code spans.

The distinction between dictionaries and records is syntactic: dictionary keys use plain text or code spans, while record keys use strong emphasis.
Record syntax (`**Key**: Value`) is the conventional notation for metadata that the Lace toolset interprets.

Tags
----

A **tag list** is a parenthesized, comma-separated sequence of names, such as `(public)` or `(private, frozen)`.
Tags appear as annotations on metadata values---for example, on items in a **Parts** or **Modules** list.

Tag names are compared case-insensitively (for ASCII characters) and whitespace around tag names is ignored.
